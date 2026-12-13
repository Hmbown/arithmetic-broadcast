import CutPrice
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Uncross a feasible cut dual globally. Fixing its total mass gives
a compact domain without any strict positivity assumption on the edge
lengths. Maximize the sum of squared cut sizes against the weights. -/
namespace ArithmeticBroadcast
open Finset
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K]

def CutFeasible (ℓ : Option K → Option K → ℝ) (w : Finset (Option K) → ℝ) : Prop :=
  (∀ A, 0 ≤ w A) ∧
  (∀ A, A = ∅ ∨ none ∈ A → w A = 0) ∧
  (∀ u v, (∑ A, if separates A u v then w A else 0) ≤ ℓ u v)

private theorem feasible_closed (ℓ : Option K → Option K → ℝ) :
    IsClosed {w | CutFeasible ℓ w} := by
  unfold CutFeasible
  rw [Set.ofPred_and, Set.ofPred_and]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · rw [Set.ofPred_forall]
    exact isClosed_iInter fun A => isClosed_le continuous_const (continuous_apply A)
  · rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro A
    by_cases h : A = ∅ ∨ none ∈ A
    · simp only [h, true_implies]
      exact isClosed_eq (continuous_apply A) continuous_const
    · simp [h]
  · rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro u
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro v
    refine isClosed_le (continuous_finsetSum _ fun A _ => ?_) continuous_const
    by_cases h : separates A u v
    · simp only [h, ite_true]
      exact continuous_apply A
    · simp only [ite_eq_right h]
      exact continuous_const

private theorem fixed_mass_compact (ℓ : Option K → Option K → ℝ) (q : ℝ) :
    IsCompact {w | CutFeasible ℓ w ∧ (∑ A, w A) = q} := by
  refine (isCompact_Icc (a := (0 : Finset (Option K) → ℝ)) (b := fun _ => q)).of_isClosed_subset
    ?_ ?_
  · rw [Set.ofPred_and]
    exact (feasible_closed ℓ).inter
      (isClosed_eq (continuous_finsetSum _ fun A _ => continuous_apply A) continuous_const)
  · rintro w ⟨hw, hs⟩
    refine ⟨hw.1, fun A => ?_⟩
    exact (single_le_sum (fun T _ => hw.1 T) (mem_univ A)).trans_eq hs

private def shiftCut (w : Finset (Option K) → ℝ) (A B : Finset (Option K))
    (m : ℝ) (T : Finset (Option K)) : ℝ :=
  w T + ((if T = A ∩ B then m else 0) + (if T = A ∪ B then m else 0)) -
    ((if T = A then m else 0) + (if T = B then m else 0))

private theorem shift_sum (w : Finset (Option K) → ℝ) (A B : Finset (Option K))
    (m : ℝ) (f : Finset (Option K) → ℝ) :
    (∑ T, f T * shiftCut w A B m T) =
      (∑ T, f T * w T) + (f (A ∩ B) + f (A ∪ B)) * m - (f A + f B) * m := by
  simp [shiftCut, mul_sub, mul_add, mul_ite, sum_sub_distrib, sum_add_distrib, add_mul]

private theorem shift_feasible {ℓ : Option K → Option K → ℝ} {w : Finset (Option K) → ℝ}
    (hw : CutFeasible ℓ w) {A B : Finset (Option K)} (ha : 0 < w A) (hb : 0 < w B)
    (hne : A ≠ B) (hd : ¬ Disjoint A B) :
    CutFeasible ℓ (shiftCut w A B (min (w A) (w B))) := by
  let m := min (w A) (w B)
  have hm : 0 ≤ m := le_min ha.le hb.le
  refine ⟨?_, ?_, ?_⟩
  · intro T
    apply sub_nonneg.mpr
    refine le_trans ?_ (le_add_of_nonneg_right (add_nonneg (by split <;> first | exact hm | exact le_rfl)
      (by split <;> first | exact hm | exact le_rfl)))
    by_cases hta : T = A
    · subst T
      simp [hne]
    · by_cases htb : T = B
      · subst T
        simp [hta]
      · simpa [hta, htb] using hw.1 T
  · intro T hT
    have hna : ¬(A = ∅ ∨ none ∈ A) := fun h => ha.ne' (hw.2.1 A h)
    have hnb : ¬(B = ∅ ∨ none ∈ B) := fun h => hb.ne' (hw.2.1 B h)
    have hi : T ≠ A ∩ B := by
      rintro rfl
      rcases hT with h | h
      · exact hd (disjoint_iff_inter_eq_empty.mpr h)
      · exact hna (.inr (mem_inter.mp h).1)
    have hu : T ≠ A ∪ B := by
      rintro rfl
      rcases hT with h | h
      · exact hna (.inl (union_eq_empty.mp h).1)
      · exact (mem_union.mp h).elim (fun h => hna (.inr h)) (fun h => hnb (.inr h))
    have hta : T ≠ A := by rintro rfl; exact hna hT
    have htb : T ≠ B := by rintro rfl; exact hnb hT
    simp [shiftCut, hi, hu, hta, htb, hw.2.1 T hT]
  · intro u v
    have h := shift_sum w A B m (fun T => if separates T u v then 1 else 0)
    simp only [add_mul, ite_mul, one_mul, zero_mul] at h
    rw [h]
    exact (sub_le_iff_le_add.mpr (add_le_add (hw.2.2 u v) (uncrossing_price_le A B u v hm)))

/-- Every feasible rooted cut dual has a laminar representative of identical
total mass. In particular this works starting from any dual optimum. -/
theorem laminar_dual (ℓ : Option K → Option K → ℝ) (w : Finset (Option K) → ℝ)
    (hw : CutFeasible ℓ w) :
    ∃ y, CutFeasible ℓ y ∧ (∑ A, y A) = (∑ A, w A) ∧
      ∀ A B, 0 < y A → 0 < y B → A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  let f := fun A : Finset (Option K) => (A.card : ℝ)^2
  have cont : Continuous (fun y : Finset (Option K) → ℝ => ∑ A, f A * y A) :=
    continuous_finsetSum _ fun A _ => continuous_const.mul (continuous_apply A)
  obtain ⟨y, ⟨hy, hs⟩, hmax⟩ :=
    (fixed_mass_compact ℓ (∑ A, w A)).exists_isMaxOn ⟨w, hw, rfl⟩ cont.continuousOn
  refine ⟨y, hy, hs, ?_⟩
  intro A B ha hb
  by_contra! h
  obtain ⟨hab, hba, hd⟩ := h
  let m := min (y A) (y B)
  have hm : 0 < m := lt_min ha hb
  have hf : f A + f B < f (A ∩ B) + f (A ∪ B) := by
    unfold f
    exact_mod_cast uncrossing_potential_lt A B hab hba
  have mass : (∑ T, shiftCut y A B m T) = (∑ T, w T) := by
    simpa [hs] using shift_sum y A B m (fun _ => 1)
  have hfeas := shift_feasible hy ha hb (fun he => hab he.le) hd
  have hbound : (∑ T, f T * shiftCut y A B m T) ≤ ∑ T, f T * y T :=
    hmax (show shiftCut y A B m ∈ _ from ⟨hfeas, mass⟩)
  rw [shift_sum] at hbound
  linarith only [hbound, mul_lt_mul_of_pos_right hf hm]

#print axioms laminar_dual
end
end ArithmeticBroadcast
