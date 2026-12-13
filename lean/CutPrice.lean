import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

/-!
# Charging a network to a cut in a supplied dual certificate

The incidence matrix can encode any finite family of cuts, including the
positive support of a laminar dual. The argument does not require dual
optimality. The uncrossing lemmas establish the local edge inequalities
used in seeking a laminar certificate.
-/

namespace ArithmeticBroadcast

section Charging

variable {I E : Type*} [Fintype I] [Fintype E]

/-- Total wire capacity crossing the indexed cut. -/
noncomputable def crossingCapacity (crosses : I → E → Bool) (x : E → ℝ) (i : I) : ℝ :=
  ∑ e, if crosses i e then x e else 0

/-- Double counting with an edgewise feasible dual. -/
theorem weighted_cut_bound (crosses : I → E → Bool) (w : I → ℝ) (x ℓ : E → ℝ)
    (hx : ∀ e, 0 ≤ x e)
    (hprice : ∀ e, (∑ i, if crosses i e then w i else 0) ≤ ℓ e) :
    ∑ i, w i * crossingCapacity crosses x i ≤ ∑ e, ℓ e * x e := by
  calc
    _ = ∑ e, (∑ i, if crosses i e then w i else 0) * x e := by
      simp only [crossingCapacity, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
      cases crosses i e <;> simp
    _ ≤ _ := Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_right (hprice e) (hx e)

/-- The charged cut can be chosen in the positive support of the dual,
even if some of the indexed cuts are assigned zero weight. -/
theorem exists_charged_cut (crosses : I → E → Bool) (w : I → ℝ) (x ℓ : E → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i, w i) (hx : ∀ e, 0 ≤ x e)
    (hprice : ∀ e, (∑ i, if crosses i e then w i else 0) ≤ ℓ e) :
    ∃ i, 0 < w i ∧ (∑ j, w j) * crossingCapacity crosses x i ≤ ∑ e, ℓ e * x e := by
  obtain ⟨j, hj, hjpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hw i)).mp hpos
  let support := Finset.univ.filter fun i => 0 < w i
  have hs : support.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hjpos⟩⟩
  obtain ⟨i, hi, hmin⟩ := support.exists_min_image (crossingCapacity crosses x) hs
  refine ⟨i, (Finset.mem_filter.mp hi).2, ?_⟩
  refine le_trans ?_ (weighted_cut_bound crosses w x ℓ hx hprice)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rcases (hw k).eq_or_lt with heq | hlt
  · rw [← heq, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (hmin k (Finset.mem_filter.mpr ⟨hk, hlt⟩)) (hw k)

end Charging

section Uncrossing

variable {V : Type*} [DecidableEq V]

/-- Binary edge incidence of a cut on vertices. -/
def separates (A : Finset V) (u v : V) : Bool :=
  decide (u ∈ A) != decide (v ∈ A)

/-- The loss is exactly two when the edge joins the two opposite differences. -/
theorem uncrossing_identity (A B : Finset V) (u v : V) :
    (separates A u v).toNat + (separates B u v).toNat =
      (separates (A ∩ B) u v).toNat + (separates (A ∪ B) u v).toNat +
        if (u ∈ A \ B ∧ v ∈ B \ A) ∨ (v ∈ A \ B ∧ u ∈ B \ A) then 2 else 0 := by
  by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;>
    by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B <;>
    simp [separates, huA, hvA, huB, hvB]

theorem uncrossing_le (A B : Finset V) (u v : V) :
    (separates (A ∩ B) u v).toNat + (separates (A ∪ B) u v).toNat ≤
      (separates A u v).toNat + (separates B u v).toNat := by
  rw [uncrossing_identity A B]
  exact Nat.le_add_right _ _

/-- Moving equal nonnegative mass from both cuts to their union and
intersection cannot increase the dual charge on any edge. -/
theorem uncrossing_price_le (A B : Finset V) (u v : V) {m : ℝ} (hm : 0 ≤ m) :
    (if separates (A ∩ B) u v then m else 0) + (if separates (A ∪ B) u v then m else 0) ≤
      (if separates A u v then m else 0) + (if separates B u v then m else 0) := by
  have h := uncrossing_le A B u v
  have charge (x : Bool) : (x.toNat : ℝ) * m = if x then m else 0 := by
    cases x <;> simp
  have h' := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h) hm
  simpa only [Nat.cast_add, add_mul, charge] using h'

/-- On incomparable cuts the sum of the squared cardinalities strictly
increases. Use this potential when choosing between dual maximizers. -/
theorem uncrossing_potential_lt (A B : Finset V) (ha : ¬ A ⊆ B) (hb : ¬ B ⊆ A) :
    A.card ^ 2 + B.card ^ 2 < (A ∩ B).card ^ 2 + (A ∪ B).card ^ 2 := by
  have hiA : (A ∩ B).card < A.card :=
    Finset.card_lt_card ⟨Finset.inter_subset_left, fun h => ha (h.trans Finset.inter_subset_right)⟩
  have hiB : (A ∩ B).card < B.card :=
    Finset.card_lt_card ⟨Finset.inter_subset_right, fun h => hb (h.trans Finset.inter_subset_left)⟩
  obtain ⟨a, hA⟩ := Nat.exists_eq_add_of_le hiA.le
  obtain ⟨b, hB⟩ := Nat.exists_eq_add_of_le hiB.le
  have hU : (A ∪ B).card = (A ∩ B).card + a + b := by
    have := Finset.card_union_add_card_inter A B
    omega
  have hab : 0 < a * b := Nat.mul_pos (by omega) (by omega)
  rw [hU, hA, hB]
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]
  omega

end Uncrossing

#print axioms exists_charged_cut
#print axioms uncrossing_identity
#print axioms uncrossing_le
#print axioms uncrossing_price_le
#print axioms uncrossing_potential_lt

end ArithmeticBroadcast
