import Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Group networks by their assigned cut. Only the chosen flattening of
each summand contributes to the total rank budget. -/
namespace ArithmeticBroadcast
open Finset Submodule
noncomputable section

variable {S I J : Type} [DecidableEq S] {B : Finset S} {d m : ℕ}

theorem cutRank_smul_le (e : Fin m ≃ (↥B → Fin d)) (a : ℂ) (T : (S → Fin d) → ℂ) :
    cutRank e (a • T) ≤ cutRank e T := by
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨x,rfl⟩
  change a • column e T x ∈ span ℂ (Set.range (column e T))
  exact Submodule.smul_mem _ _ (subset_span (Set.mem_range_self x))

theorem cutRank_add_le (e : Fin m ≃ (↥B → Fin d)) (T U : (S → Fin d) → ℂ) :
    cutRank e (T + U) ≤ cutRank e T + cutRank e U := by
  refine le_trans ?_ (Submodule.finrank_add_le_finrank_add_finrank
    (span ℂ (Set.range (column e T))) (span ℂ (Set.range (column e U))))
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨x,rfl⟩
  change column e T x + column e U x ∈
    span ℂ (Set.range (column e T)) ⊔ span ℂ (Set.range (column e U))
  exact Submodule.add_mem_sup (subset_span (Set.mem_range_self x))
    (subset_span (Set.mem_range_self x))

theorem cutRank_sum_le (e : Fin m ≃ (↥B → Fin d)) (T : J → (S → Fin d) → ℂ)
    (s : Finset J) : cutRank e (∑ j ∈ s, T j) ≤ ∑ j ∈ s, cutRank e (T j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    have eq : span ℂ (Set.range (column e 0)) = ⊥ := by
      apply le_bot_iff.mp
      apply span_le.mpr
      rintro _ ⟨x,rfl⟩
      exact (⊥ : Submodule ℂ (Fin m → ℂ)).zero_mem
    unfold cutRank
    rw [eq, finrank_bot]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (cutRank_add_le e _ _).trans (Nat.add_le_add_left ih _)

variable [Fintype I] [DecidableEq I] [Fintype J]

theorem group_ranks (A : I → Finset S) (n : I → ℕ)
    (e : ∀ i, Fin (n i) ≃ (↥(A i) → Fin d)) (T : J → (S → Fin d) → ℂ) (c : J → I) :
    ∃ parts : I → (S → Fin d) → ℂ, (∀ x, (∑ j, T j x) = ∑ i, parts i x) ∧
      (∑ i, cutRank (e i) (parts i)) ≤ ∑ j, cutRank (e (c j)) (T j) := by
  refine ⟨fun i => ∑ j with c j = i, T j, ?_, ?_⟩
  · intro x
    simp only [Finset.sum_apply]
    exact (sum_fiberwise univ c (fun j => T j x)).symm
  · rw [← sum_fiberwise univ c (fun j => cutRank (e (c j)) (T j))]
    refine sum_le_sum fun i _ => (cutRank_sum_le (e i) T _).trans ?_
    refine sum_le_sum fun j hj => ?_
    rw [(mem_filter.mp hj).2]

#print axioms cutRank_smul_le
#print axioms group_ranks
end
end ArithmeticBroadcast
