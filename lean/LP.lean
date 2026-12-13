import LaminarDual
import Cover

/-! The dual value is the attained cost of a cheapest fractional cover.
Edges are ordered pairs of distinct sites. For symmetric lengths, the two
orientations have identical incidence and price, so capacities add. -/
namespace ArithmeticBroadcast
open Finset
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K]

abbrev WireEdge (K : Type) := {p : Option K × Option K // p.1 ≠ p.2}

/-- Every nonempty cut oriented away from the root has unit coverage. -/
def WireCover (x : WireEdge K → ℝ) : Prop :=
  (∀ e, 0 ≤ x e) ∧ ∀ A : Finset (Option K), A.Nonempty → none ∉ A →
    1 ≤ ∑ e, if separates A e.val.1 e.val.2 then x e else 0

def IsWirePrice (ℓ : Option K → Option K → ℝ) (C : ℝ) : Prop :=
  ∃ x : WireEdge K → ℝ, WireCover x ∧ (∑ e, x e * ℓ e.val.1 e.val.2) = C ∧
    ∀ z, WireCover z → C ≤ ∑ e, z e * ℓ e.val.1 e.val.2

theorem IsWirePrice.unique {ℓ : Option K → Option K → ℝ} {C D : ℝ}
    (hC : IsWirePrice ℓ C) (hD : IsWirePrice ℓ D) : C = D := by
  obtain ⟨x,hx,hc,low⟩ := hC
  obtain ⟨y,hy,hd,low'⟩ := hD
  exact le_antisymm ((low y hy).trans_eq hd) ((low' x hx).trans_eq hc)

/-- Weak duality follows by double counting the cut loads. -/
theorem cut_weight_le_wire_cost {ℓ : Option K → Option K → ℝ}
    {w : Finset (Option K) → ℝ} (hw : CutFeasible ℓ w)
    {x : WireEdge K → ℝ} (hx : WireCover x) :
    (∑ A, w A) ≤ ∑ e, x e * ℓ e.val.1 e.val.2 := by
  let cross := fun (A : Finset (Option K)) (e : WireEdge K) => separates A e.val.1 e.val.2
  have h := weighted_cut_bound cross w x (fun e => ℓ e.val.1 e.val.2)
    hx.1 (fun e => hw.2.2 e.val.1 e.val.2)
  refine le_trans ?_ (h.trans_eq (sum_congr rfl fun _ _ => mul_comm _ _))
  apply sum_le_sum
  intro A _
  by_cases ha : A = ∅ ∨ none ∈ A
  · rw [hw.2.1 _ ha, zero_mul]
  · push Not at ha
    exact le_mul_of_one_le_right (hw.1 A) (hx.2 A ha.1 ha.2)

private abbrev RootCut (K : Type) [DecidableEq K] :=
  {A : Finset (Option K) // A.Nonempty ∧ none ∉ A}

private def liftCut (y : RootCut K → ℝ) (A : Finset (Option K)) : ℝ :=
  if h : A.Nonempty ∧ none ∉ A then y ⟨A,h⟩ else 0

private theorem sum_liftCut (y : RootCut K → ℝ) (f : Finset (Option K) → ℝ → ℝ)
    (hzero : ∀ A, f A 0 = 0) :
    (∑ A, f A (liftCut y A)) = ∑ i, f i.val (y i) := by
  symm
  refine Fintype.sum_of_injective (fun i : RootCut K => i.val) Subtype.val_injective _ _ ?_ ?_
  · intro A ha
    have hn : ¬ (A.Nonempty ∧ none ∉ A) := fun h => ha ⟨⟨A,h⟩,rfl⟩
    simp [liftCut, hn, hzero]
  · intro i
    simp [liftCut, i.property.1, i.property.2]

private def incidence (i : RootCut K) (e : WireEdge K) : ℝ :=
  if separates i.val e.val.1 e.val.2 then 1 else 0

/-- The finite matrix dual has only legal rows and off-diagonal edges.
Extending it by zero gives a feasible function on all cuts. -/
private theorem lift_feasible {ℓ : Option K → Option K → ℝ}
    {w : Finset (Option K) → ℝ} (hw : CutFeasible ℓ w) (y : RootCut K → ℝ)
    (hy : ∀ i, 0 ≤ y i)
    (load : ∀ e, ∑ i, y i * incidence i e ≤ ℓ e.val.1 e.val.2) :
    CutFeasible ℓ (liftCut y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A
    unfold liftCut
    split
    · exact hy _
    · exact le_rfl
  · intro A h
    have hn : ¬ (A.Nonempty ∧ none ∉ A) :=
      fun h' => h.elim h'.1.ne_empty h'.2
    exact dite_eq_right hn
  · intro a b
    by_cases h : a = b
    · subst b
      simpa [separates] using hw.2.2 a a
    · rw [sum_liftCut y (fun A x => if separates A a b then x else 0) (by simp)]
      simpa only [incidence, mul_ite, mul_one, mul_zero] using load ⟨(a,b),h⟩

theorem isWirePrice_of_optimal {ℓ : Option K → Option K → ℝ}
    {w : Finset (Option K) → ℝ}
    (hp : ∀ a b, a ≠ b → 0 < ℓ a b) (hw : CutFeasible ℓ w) (hc : 0 < ∑ A, w A)
    (opt : ∀ y, CutFeasible ℓ y → (∑ A, y A) ≤ (∑ A, w A)) :
    IsWirePrice ℓ (∑ A, w A) := by
  have bound (y : RootCut K → ℝ) (hy : ∀ i, 0 ≤ y i)
      (load : ∀ e, ∑ i, y i * incidence i e ≤ ℓ e.val.1 e.val.2) :
      ∑ i, y i ≤ ∑ A, w A := by
    have h := opt _ (lift_feasible hw y hy load)
    exact (sum_liftCut y (fun _ x => x) (fun _ => rfl)).symm.trans_le h
  obtain ⟨x,hx,cover,cost⟩ := primal_of_dual_bound incidence
    (fun e => ℓ e.val.1 e.val.2) _ (fun e => hp _ _ e.property) hc bound
  have primal : WireCover x := by
    refine ⟨hx, fun A ha hn => ?_⟩
    simpa only [incidence, mul_ite, mul_one, mul_zero] using cover ⟨A,ha,hn⟩
  exact ⟨x, primal, le_antisymm cost (cut_weight_le_wire_cost hw primal),
    fun _ hz => cut_weight_le_wire_cost hw hz⟩

#print axioms isWirePrice_of_optimal
end
end ArithmeticBroadcast
