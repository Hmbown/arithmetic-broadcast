import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A valuation on the complex numbers above two certifies that a dyadic
perturbation of the diagonal has no nonzero common contraction zero. -/
namespace ArithmeticBroadcast
open Finset

/-- Extend the prime two from the copy of ℤ in ℂ to a valuation ring. -/
theorem valuation_at_two : ∃ V : ValuationSubring ℂ, (2 : ℂ)⁻¹ ∉ V := by
  let A := (Int.castRingHom ℂ).range
  have hp : Ideal.span ({2} : Set A) ≠ ⊤ := by
    intro he
    obtain ⟨x, hx⟩ := isUnit_iff_exists_inv.mp (Ideal.span_singleton_eq_top.mp he)
    obtain ⟨z, hz⟩ := x.property
    have heq := congrArg A.subtype hx
    rw [map_mul, map_ofNat, map_one] at heq
    change 2 * x.val = (1 : ℂ) at heq
    change (z : ℂ) = x.val at hz
    rw [← hz] at heq
    have : 2 * z = (1 : ℤ) := by exact_mod_cast heq
    omega
  obtain ⟨V, _, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hp
  have h2 : (2 : ℂ) ∈ V.nonunits := hV ⟨2, Ideal.subset_span rfl, map_ofNat A.subtype 2⟩
  exact ⟨V, (V.mem_nonunits_iff_or.mp h2).resolve_left (by norm_num)⟩

/-- Divisibility by powers of two descends from the valuation ring to ℤ. -/
theorem descend_two {V : ValuationSubring ℂ} (hV : (2 : ℂ)⁻¹ ∉ V)
    (n : ℕ) (z : ℤ) (a : ℂ) (ha : a ∈ V) (he : (z : ℂ) = 2^n * a) : (2 : ℤ)^n ∣ z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc] at he
    rcases Int.even_or_odd z with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hz : z = 2 * u := hu.trans (two_mul _).symm
      have he' : (u : ℂ) = 2^n * a := by
        apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
        rw [hz, Int.cast_mul, Int.cast_ofNat] at he
        exact he
      rw [hz, pow_succ']
      exact mul_dvd_mul_left _ (ih u he')
    · have he' : (2 : ℂ) * (2^n*a - u) = 1 := by
        rw [hu, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one] at he
        rw [mul_sub, ← he, add_sub_cancel_left]
      exfalso
      apply hV
      rw [inv_eq_of_mul_eq_one_right he']
      exact V.toSubring.sub_mem (V.toSubring.mul_mem
        (V.toSubring.pow_mem (ofNat_mem _ 2) n) ha) (intCast_mem _ u)

theorem valuation_pivot {X : Type} [Fintype X] (V : ValuationSubring ℂ) (x : X → ℂ)
    (hx : x ≠ 0) : ∃ i, x i ≠ 0 ∧ ∀ j, ∃ a : V, (a : ℂ) * x i = x j := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun i => V.valuation (x i)) ⟨j, mem_univ _⟩
  have hb (k : X) := (V.valuation_le_iff (x k) (x i)).mp (hi k (mem_univ k))
  refine ⟨i, ?_, hb⟩
  intro hz
  obtain ⟨a, ha⟩ := hb j
  apply hj
  rw [← ha, hz, mul_zero]
  rfl

/-- The modulus need only be larger than the largest allowed diagonal.
For a common contraction zero, normalize the variable of maximal valuation
to one. The other variables are integral in the same valuation ring. -/
theorem no_common_contraction {X K : Type} [Fintype X] [Fintype K] [DecidableEq K]
    (b q : ℕ) (hq : 1 ≤ q) (z g : X → (K → X) → ℤ)
    (diag : ∀ i, 0 < z i (fun _ => i) + 2^(b+q)*g i (fun _ => i) ∧
      z i (fun _ => i) + 2^(b+q)*g i (fun _ => i) < 2^(b+1))
    (off : ∀ i u, u ≠ (fun _ => i) → z i u + 2^(b+q)*g i u = 0)
    (x : X → ℂ) (hx : x ≠ 0) :
    ¬ ∀ i, (∑ u : K → X, (z i u : ℂ)*∏ k, x (u k)) = 0 := by
  classical
  intro hzero
  obtain ⟨V, hV⟩ := valuation_at_two
  obtain ⟨i, hi, hp⟩ := valuation_pivot V x hx
  choose y hy using hp
  have hyi : (y i : ℂ) = 1 := by
    apply mul_right_cancel₀ hi
    rw [hy, one_mul]
  let Y (u : K → X) := ∏ k, (y (u k) : ℂ)
  have vanish : ∑ u, (z i u : ℂ) * Y u = 0 := by
    have hprod : (∏ _ : K, x i) ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => hi
    apply mul_right_cancel₀ hprod
    rw [sum_mul, zero_mul, ← hzero i]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_assoc]
    unfold Y
    rw [← prod_mul_distrib]
    simp only [hy]
  let a := ∑ u, (g i u : ℂ) * Y u
  have ha : a ∈ V := by
    exact V.toSubring.sum_mem fun u _ => V.toSubring.mul_mem (intCast_mem _ _)
      (V.toSubring.prod_mem fun k _ => (y (u k)).property)
  let c (u : K → X) := z i u + 2^(b+q)*g i u
  let u₀ : K → X := fun _ => i
  have coeff : (c u₀ : ℂ) = 2^(b+q) * a := by
    calc
      _ = ∑ u, (c u : ℂ) * Y u := by
        rw [sum_eq_single u₀]
        · simp [Y, u₀, hyi]
        · intro u _ hu
          rw [show c u = 0 from off i u hu, Int.cast_zero, zero_mul]
        · simp
      _ = _ := by
        simp only [c, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
          add_mul, mul_assoc, sum_add_distrib, vanish, zero_add, a, mul_sum]
  have hd : (2 : ℤ)^(b+q) ∣ c u₀ := descend_two hV _ _ _ ha coeff
  have hlt : c u₀ < 2^(b+q) :=
    (diag i).2.trans_le (pow_le_pow_right₀ (by decide) (Nat.add_le_add_left hq _))
  exact hlt.not_ge (Int.le_of_dvd (diag i).1 hd)

#print axioms no_common_contraction
end ArithmeticBroadcast
