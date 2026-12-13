import SlotTest
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! An integral coordinate of a tensor-power test is a sum of monomials
with slots ordered.  We work with an arbitrary list of these monomials.
Only their aggregate input is integral; the separate cut terms may be complex. -/
namespace ArithmeticBroadcast
open Finset
variable {X M I : Type} [Fintype M] {t : ℕ}

def evaluateSlots {K : Type} [CommRing K] (a : M → ℤ) (slots : M → Fin t → X)
    (x : Fin t → X → K) : K :=
  ∑ p, (a p : K) * ∏ j, x j (slots p j)

theorem slot_expansion {K : Type} [CommRing K] [Fintype I]
    (a : M → ℤ) (slots : M → Fin t → X) (x : Fin t → I → X → K) :
    evaluateSlots a slots (fun j v => ∑ i, x j i v) =
      ∑ w : Fin t → I, evaluateSlots a slots (fun j => x j (w j)) := by
  unfold evaluateSlots
  rw [Finset.sum_comm (s := (univ : Finset (Fin t → I)))]
  refine sum_congr rfl fun p _ => ?_
  rw [Fintype.prod_sum (κ := fun _ => I) (fun j i => x j i (slots p j)), mul_sum]

theorem binary_expansion (a : M → ℤ) (slots : M → Fin t → X)
    (z g : X → ℤ) (u : ℤ) :
    evaluateSlots a slots (fun _ v => z v + u * g v) =
      ∑ s : Finset (Fin t), u ^ s.card *
        evaluateSlots a slots (fun j => if j ∈ s then g else z) := by
  simp only [evaluateSlots, Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset (Finset (Fin t))))]
  refine sum_congr rfl fun p _ => ?_
  simp_rw [add_comm (z _) (u * _)]
  rw [Fintype.prod_add (fun j => u * g (slots p j)) (fun j => z (slots p j)), mul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [ite_apply, Finset.prod_ite, Finset.prod_mul_distrib, Finset.prod_const]
  have h1 : (univ.filter fun j => j ∈ s) = s := by ext; simp
  have h2 : (univ.filter fun j => j ∉ s) = sᶜ := by ext; simp
  rw [h1,h2]
  ring

theorem clean_coefficient [Fintype I] [DecidableEq I]
    (a : M → ℤ) (slots : M → Fin t → X) (z g : X → ℤ) (parts : I → X → ℂ)
    (hz : ∀ v, (z v : ℂ) = ∑ i, parts i v)
    (s : Finset (Fin t)) (few : 2 * s.card < t)
    (kill : ∀ w : Fin t → Option I, 2 * count w none < t →
      evaluateSlots a slots (fun j => (w j).elim (fun v => (g v : ℂ)) parts) = 0) :
    evaluateSlots a slots (fun j => if j ∈ s then g else z) = 0 := by
  let x (j : Fin t) (i : Option I) (v : X) : ℂ :=
    if j ∈ s then (if i = none then (g v : ℂ) else 0) else i.elim 0 parts v
  have hx (j : Fin t) (v : X) :
      ((((if j ∈ s then g else z) v : ℤ) : ℂ)) = ∑ i, x j i v := by
    rw [Fintype.sum_option]
    by_cases h : j ∈ s <;> simp [x, h, hz]
  apply (Int.cast_eq_zero (α := ℂ)).mp
  have hc : (evaluateSlots a slots (fun j => if j ∈ s then g else z) : ℤ) =
      evaluateSlots a slots (fun j v => ∑ i, x j i v) := by
    simp only [evaluateSlots, Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_id, hx]
  rw [hc, slot_expansion]
  apply sum_eq_zero
  intro w _
  by_cases h : ∀ j, w j = none ↔ j ∈ s
  · have he : count w none = s.card := by
      unfold count
      congr 1
      ext
      simp [h]
    have eq : (fun j => x j (w j)) = (fun j => (w j).elim (fun v => (g v : ℂ)) parts) := by
      funext j v
      specialize h j
      cases heq : w j with
      | none => simp [x, h.mp heq]
      | some i => simp [x, show j ∉ s by intro hi; simp [heq] at h; exact h hi]
    rw [eq]
    exact kill w (by rw [he]; exact few)
  · push Not at h
    obtain ⟨j, hj⟩ := h
    apply sum_eq_zero
    intro p _
    apply mul_eq_zero_of_right
    apply prod_eq_zero (mem_univ j)
    cases heq : w j <;> by_cases hm : j ∈ s <;> simp_all [x]

theorem coordinate_height (a : M → ℤ) (slots : M → Fin t → X)
    (v : X → ℤ) (D : ℕ) (h : ∀ x, (v x).natAbs ≤ D) :
    (evaluateSlots a slots (fun _ => v)).natAbs ≤ (∑ p, (a p).natAbs) * D^t := by
  unfold evaluateSlots
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun p _ => ?_
  rw [Int.natAbs_mul]
  apply Nat.mul_le_mul_left
  have aux : (∏ j, v (slots p j)).natAbs = ∏ j, (v (slots p j)).natAbs := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_natAbs, Nat.cast_prod, abs_prod]
  rw [aux]
  exact (prod_le_prod (fun j _ => h (slots p j))).trans (by simp)

/-- For scaled input z + 2^(b+q) g, the only geometric hypotheses are
nonvanishing and annihilation of the individual complex words. -/
theorem integer_slot_bound [Fintype I] [DecidableEq I]
    {b q H D W : ℕ} (ht : 0 < t) (a : M → ℤ) (slots : M → Fin t → X)
    (z g : X → ℤ) (parts : I → X → ℂ) (hz : ∀ v, (z v : ℂ) = ∑ i, parts i v)
    (kill : ∀ w : Fin t → Option I, 2 * count w none < t →
      evaluateSlots a slots (fun j => (w j).elim (fun v => (g v : ℂ)) parts) = 0)
    (hne : evaluateSlots a slots (fun _ v => z v + 2^(b+q) * g v) ≠ 0)
    (ha : ∑ p, (a p).natAbs ≤ W)
    (hv : ∀ v, (z v + 2^(b+q) * g v).natAbs ≤ D)
    (height : W * D^t ≤ 2^((b+H)*t)) : q ≤ b + 2*H := by
  let y := evaluateSlots a slots (fun _ v => z v + 2^(b+q) * g v)
  have dvd : (2:ℤ)^((b+q)*((t+1)/2)) ∣ y := by
    unfold y
    rw [binary_expansion, pow_mul]
    apply dvd_sum
    intro s _
    by_cases h : 2 * s.card < t
    · rw [clean_coefficient a slots z g parts hz s h kill, mul_zero]
      exact dvd_zero _
    · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have hd := Int.natAbs_dvd_natAbs.mpr dvd
  rw [Int.natAbs_pow] at hd
  have size : y.natAbs ≤ 2^((b+H)*t) :=
    (coordinate_height a slots _ D hv).trans ((Nat.mul_le_mul_right _ ha).trans height)
  have h := (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
    ((Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd).trans size)
  have ht' : (b+q)*t ≤ ((b+H)+(b+H))*t := by
    calc
      _ ≤ (b+q)*((t+1)/2+(t+1)/2) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by rw [Nat.mul_add, Nat.add_mul (b+H)]; exact Nat.add_le_add h h
  have := Nat.le_of_mul_le_mul_right ht' ht
  omega

#print axioms integer_slot_bound
end ArithmeticBroadcast
