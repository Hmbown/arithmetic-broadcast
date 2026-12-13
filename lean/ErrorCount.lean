import Words

/-! The Euclidean error controls two counts after scaling by 2^b. Each
nonzero off-diagonal coordinate costs at least one squared unit, and
each discarded diagonal coordinate costs at least 4^b squared units. -/
namespace ArithmeticBroadcast
open Finset

private theorem penalty_count {X Y : Type} [Fintype X] (E : X → ℂ)
    (e : Y ↪ X) (s : Finset Y) (c : ℝ) (penalty : ∀ j ∈ s, c ≤ ‖E (e j)‖) (hc : 0 ≤ c) :
    (s.card : ℝ) * c^2 ≤ ‖(WithLp.toLp 2 E : EuclideanSpace ℂ X)‖^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change (s.card : ℝ) * c^2 ≤ ∑ x, ‖E x‖^2
  calc
    _ = ∑ _j ∈ s, c^2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ s, ‖E (e j)‖^2 := sum_le_sum (fun j hj => pow_le_pow_left₀ hc (penalty j hj) _)
    _ = ∑ x ∈ s.map e, ‖E x‖^2 := (sum_map s e (fun x => ‖E x‖^2)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

private theorem diagonal_penalty (a : ℤ) (b : ℕ)
    (h : ¬ (0 < a ∧ a < 2^(b+1))) :
    (2:ℝ)^b ≤ ‖((a - (2:ℤ)^b : ℤ) : ℂ)‖ := by
  rw [Complex.norm_intCast, ← Int.cast_abs]
  have h' : (2:ℤ)^b ≤ |a - 2^b| := by
    rw [le_abs]
    rw [pow_succ] at h
    omega
  exact_mod_cast h'

theorem error_count {K : Type} [Fintype K] [DecidableEq K] {d b q : ℕ} {ε : ℝ}
    (hε : 0 ≤ ε) (he : ε ≤ 1/2)
    (z g : (Option K → Fin d) → ℤ) (E : (Option K → Fin d) → ℂ)
    (hE : ‖(WithLp.toLp 2 E : EuclideanSpace ℂ (Option K → Fin d))‖ ≤
      (2^b * Real.sqrt d)*ε)
    (input : diagonal ((2:ℂ)^b) + E = fun x => ((z x + 2^(b+q)*g x : ℤ) : ℂ)) :
    let B := fun x => z x + 2^(b+q)*g x
    4 * (univ.filter fun x => x ≠ (fun _ => x none) ∧ B x ≠ 0).card ≤ 4^b*d ∧
    4 * (univ.filter fun i : Fin d => ¬ (0 < B (fun _ => i) ∧ B (fun _ => i) < 2^(b+1))).card ≤ d := by
  intro B
  let off := univ.filter fun x => x ≠ (fun _ => x none) ∧ B x ≠ 0
  let bad := univ.filter fun i : Fin d => ¬ (0 < B (fun _ => i) ∧ B (fun _ => i) < 2^(b+1))
  let e : Fin d ↪ (Option K → Fin d) :=
    ⟨fun i _ => i, fun _ _ hi => congrFun hi none⟩
  have eq (x : Option K → Fin d) : diagonal ((2:ℂ)^b) x + E x = (B x : ℂ) :=
    congrFun input x
  have hpow : ((2:ℝ)^b)^2 = 4^b := by
    rw [← pow_mul, Nat.mul_comm b 2, pow_mul]
    norm_num
  have total : 4 * ‖(WithLp.toLp 2 E : EuclideanSpace ℂ (Option K → Fin d))‖^2 ≤
      (4:ℝ)^b*d := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hE 2)
      (show (0:ℝ) ≤ 4 by norm_num)).trans ?_
    rw [mul_pow, mul_pow, hpow, Real.sq_sqrt (by positivity)]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε he 2) (by positivity))
      (by positivity)).trans ?_
    exact le_of_eq (by ring)
  constructor
  · have off_cost (x : Option K → Fin d) (hx : x ∈ off) : (1:ℝ) ≤ ‖E x‖ := by
      obtain ⟨hne, hB⟩ := (mem_filter.mp hx).2
      have h : ¬ ∀ i j, x i = x j := fun h => hne (funext fun i => h i none)
      have h' := eq x
      simp only [diagonal, ite_eq_right h, zero_add] at h'
      rw [h', Complex.norm_intCast, ← Int.cast_abs]
      have hb : (1:ℤ) ≤ |B x| := by
        have := abs_pos.mpr hB
        omega
      exact_mod_cast hb
    have hh := penalty_count E (Function.Embedding.refl _) off 1 off_cost (by norm_num)
    rw [one_pow, mul_one] at hh
    exact_mod_cast (mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 4 by norm_num)).trans total
  · have bad_cost (i : Fin d) (hi : i ∈ bad) : (2:ℝ)^b ≤ ‖E (e i)‖ := by
      have h' := eq (e i)
      have hd : diagonal ((2:ℂ)^b) (e i) = (2:ℂ)^b := by
        unfold diagonal
        exact ite_eq_left (fun _ _ => rfl)
      rw [hd] at h'
      have heq : E (e i) = ((B (e i) - (2:ℤ)^b : ℤ) : ℂ) := by
        rw [Int.cast_sub, Int.cast_pow, Int.cast_ofNat, ← h', add_sub_cancel_left]
      rw [heq]
      exact diagonal_penalty _ b (mem_filter.mp hi).2
    have hh := penalty_count E e bad (2^b) bad_cost (by positivity)
    rw [hpow] at hh
    have h := (mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ 4 by norm_num)).trans total
    rw [← mul_assoc, mul_comm _ ((4:ℝ)^b)] at h
    exact_mod_cast (le_of_mul_le_mul_left h (by positivity))

#print axioms error_count
end ArithmeticBroadcast
