import LaminarDual

/-! Attainment of the rooted packing dual and restriction to its
positive support. A positive coordinate is bounded by the price of
any edge joining its set to the root. -/
namespace ArithmeticBroadcast
open Finset
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K]

def supportCuts (y : Finset (Option K) → ℝ) :=
  univ.filter (fun A => 0 < y A)

variable {ℓ : Option K → Option K → ℝ} {y : Finset (Option K) → ℝ}

omit [DecidableEq K] in
theorem support_pos (i : ↥(supportCuts y)) : 0 < y i.val :=
  (mem_filter.mp i.property).2

theorem support_total (hy : CutFeasible ℓ y) :
    (∑ i : ↥(supportCuts y), y i.val) = ∑ A, y A := by
  rw [← sum_subtype (supportCuts y) (fun _ => Iff.rfl) y]
  exact sum_filter_of_ne fun A _ hn => lt_of_le_of_ne (hy.1 A) hn.symm

theorem support_price (hy : CutFeasible ℓ y) (u v : Option K) :
    (∑ i : ↥(supportCuts y), if separates i.val u v then y i.val else 0) =
      ∑ A, if separates A u v then y A else 0 := by
  rw [← sum_subtype (supportCuts y) (fun _ => Iff.rfl)
    (fun A => if separates A u v then y A else 0)]
  refine sum_filter_of_ne fun A _ hn => lt_of_le_of_ne (hy.1 A) ?_
  intro he
  exact hn (by simp [← he])

theorem cut_feasible_compact (ℓ : Option K → Option K → ℝ) (hℓ : ∀ u v, 0 ≤ ℓ u v) :
    IsCompact {y | CutFeasible ℓ y} := by
  let c := ∑ s, ℓ s none
  refine (isCompact_Icc (a := (0 : Finset (Option K) → ℝ)) (b := fun _ => c)).of_isClosed_subset
    ?_ ?_
  · simp only [CutFeasible, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun A =>
      isClosed_le continuous_const (continuous_apply A)) (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun A => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply A) continuous_const
    · refine isClosed_iInter fun u => isClosed_iInter fun v =>
        isClosed_le (continuous_finsetSum _ fun A _ => ?_) continuous_const
      cases separates A u v <;> simp
      · exact continuous_const
      · exact continuous_apply A
  · intro w hw
    change CutFeasible ℓ w at hw
    refine ⟨hw.1, fun A => ?_⟩
    change w A ≤ c
    by_cases bad : A = ∅ ∨ none ∈ A
    · rw [hw.2.1 A bad]
      exact sum_nonneg fun s _ => hℓ s none
    obtain ⟨hne, hroot⟩ := not_or.mp bad
    obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.mpr hne
    have hsep : separates A s none := by simp [separates, hs, hroot]
    have charge : w A ≤ ℓ s none := by
      refine le_trans ?_ (hw.2.2 s none)
      simpa only [hsep, ite_true] using single_le_sum
        (f := fun T => if separates T s none then w T else 0)
        (fun T _ => by split; exact hw.1 T; exact le_rfl) (mem_univ A)
    exact charge.trans (single_le_sum (f := fun u => ℓ u none)
      (fun u _ => hℓ u none) (mem_univ s))

/-- The dual optimum is attained with laminar positive support. -/
theorem optimal_laminar_dual (ℓ : Option K → Option K → ℝ) (hℓ : ∀ u v, 0 ≤ ℓ u v) :
    ∃ y, CutFeasible ℓ y ∧
      (∀ w, CutFeasible ℓ w → (∑ A, w A) ≤ (∑ A, y A)) ∧
      ∀ A B, 0 < y A → 0 < y B → A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  have zero : CutFeasible ℓ 0 := by simp [CutFeasible, hℓ]
  have cont : Continuous (fun w : Finset (Option K) → ℝ => ∑ A, w A) :=
    continuous_finsetSum _ fun A _ => continuous_apply A
  obtain ⟨x, hx, hmax⟩ :=
    (cut_feasible_compact ℓ hℓ).exists_isMaxOn ⟨0, zero⟩ cont.continuousOn
  obtain ⟨y, hy, htotal, hlam⟩ := laminar_dual ℓ x hx
  exact ⟨y, hy, fun w hw => le_trans (hmax (show w ∈ _ from hw)) htotal.ge, hlam⟩

#print axioms support_total
#print axioms support_price
#print axioms optimal_laminar_dual
end
end ArithmeticBroadcast
