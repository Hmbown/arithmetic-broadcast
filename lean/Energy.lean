import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A flat diagonal has exactly the trace fraction of its squared norm in a
one-sided subspace. The slice bound below permits arbitrary unused coordinates
and does not assume that the two projections commute. -/
namespace ArithmeticBroadcast
noncomputable section
open Finset Module Submodule
open scoped InnerProductSpace
variable {X B G : Type} [Fintype X] [DecidableEq X] [Fintype B] [Fintype G]

theorem diagonal_trace (U : Submodule ℂ (EuclideanSpace ℂ X)) (c : ℂ) :
    ∑ i : X, ‖U.starProjection (EuclideanSpace.single i c)‖^2 =
      (finrank ℂ U : ℝ) * ‖c‖^2 := by
  let b := stdOrthonormalBasis ℂ U
  have term (i : X) : ‖U.starProjection (EuclideanSpace.single i c)‖^2 =
      ∑ j, ‖c‖^2 * ‖(b j).val i‖^2 := by
    change ‖U.orthogonalProjectionOnto (EuclideanSpace.single i c)‖^2 = _
    rw [← b.sum_sq_norm_inner_left]
    apply sum_congr rfl
    intro j _
    rw [inner_orthogonalProjectionOnto_eq_of_mem_right, EuclideanSpace.inner_single_left,
      norm_mul, mul_pow]
    simp
  simp_rw [term]
  rw [sum_comm]
  have hn (j : Fin (finrank ℂ U)) : ∑ i, ‖(b j).val i‖^2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq]
    change ‖b j‖^2 = _
    rw [b.norm_eq_one, one_pow]
  simp_rw [← Finset.mul_sum, hn]
  simp [mul_comm]

theorem diagonal_distance (U : Submodule ℂ (X → ℂ)) (c : ℂ)
    (f : X → EuclideanSpace ℂ X) (mem : ∀ i, (f i).ofLp ∈ U) :
    ((Fintype.card X : ℝ) - finrank ℂ U) * ‖c‖^2 ≤
      ∑ i, ‖EuclideanSpace.single i c - f i‖^2 := by
  let e := (WithLp.linearEquiv 2 ℂ (X → ℂ)).symm
  let W := U.map e.toLinearMap
  have hd : finrank ℂ W = finrank ℂ U := (e.submoduleMap U).finrank_eq.symm
  have h (i : X) : ‖c‖^2 - ‖W.starProjection (EuclideanSpace.single i c)‖^2 ≤
      ‖EuclideanSpace.single i c - f i‖^2 := by
    have hi : f i ∈ W := ⟨(f i).ofLp, mem i, rfl⟩
    have hz : Wᗮ.starProjection (f i) = 0 := by
      rw [starProjection_orthogonal_val, starProjection_eq_self_iff.mpr hi, sub_self]
    have hn := Wᗮ.norm_starProjection_apply_le (EuclideanSpace.single i c - f i)
    rw [map_sub, hz, sub_zero] at hn
    have ht := W.norm_sq_eq_add_norm_sq_starProjection (EuclideanSpace.single i c)
    simp only [EuclideanSpace.single, PiLp.norm_single] at ht
    linarith [pow_le_pow_left₀ (norm_nonneg _) hn 2]
  have bound := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_sub_distrib, diagonal_trace, hd, sum_const, card_univ, nsmul_eq_mul,
    ← sub_mul] at bound
  exact bound

theorem slice_energy (U : Submodule ℂ (X → ℂ)) (p : B × X × X → G)
    (inj : Function.Injective p) (hX : 0 < Fintype.card X)
    (Y P : EuclideanSpace ℂ G) (c : B → ℂ)
    (support : ∀ g ∉ Set.range p, Y g = 0)
    (diag : ∀ z i j, Y (p (z,i,j)) = if j = i then c z else 0)
    (mem : ∀ z i, (fun j => (Y-P) (p (z,i,j))) ∈ U)
    (pyth : ‖Y‖^2 = ‖Y-P‖^2 + ‖P‖^2) :
    ‖Y-P‖^2 ≤ ‖Y‖^2 * ((finrank ℂ U : ℝ) / Fintype.card X) := by
  classical
  have total : ‖Y‖^2 = (Fintype.card X : ℝ) * ∑ z, ‖c z‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Fintype.sum_of_injective p inj
      (fun a => ‖Y (p a)‖^2) _ (fun g hg => by simp [support g hg]) (fun _ => rfl)]
    simp [Fintype.sum_prod_type, diag, apply_ite (fun v : ℂ => ‖v‖), ite_pow,
      Finset.mul_sum]
  have bound : ((Fintype.card X : ℝ) - finrank ℂ U) * (∑ z, ‖c z‖^2) ≤ ‖P‖^2 := by
    calc
      _ ≤ ∑ a, ‖P (p a)‖^2 := by
        rw [Finset.mul_sum, Fintype.sum_prod_type]
        apply sum_le_sum
        intro z _
        let f (i : X) : EuclideanSpace ℂ X := WithLp.toLp 2 (fun j => (Y-P) (p (z,i,j)))
        refine (diagonal_distance U (c z) f (mem z)).trans ?_
        rw [Fintype.sum_prod_type]
        refine sum_le_sum fun i _ => ?_
        rw [EuclideanSpace.norm_sq_eq]
        apply sum_le_sum
        intro j _
        have he : (EuclideanSpace.single i (c z) - f i) j = P (p (z,i,j)) := by
          change EuclideanSpace.single i (c z) j - (Y (p (z,i,j)) - P (p (z,i,j))) = _
          simp only [diag, EuclideanSpace.single, PiLp.single_apply, sub_sub_cancel]
        rw [he]
      _ ≤ _ := by
        rw [EuclideanSpace.norm_sq_eq, ← sum_image (f := fun g => ‖P g‖^2) inj.injOn]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hp : 0 < (Fintype.card X : ℝ) := by exact_mod_cast hX
  have hs : ‖Y-P‖^2 ≤ (finrank ℂ U : ℝ) * ∑ z, ‖c z‖^2 := by
    rw [sub_mul] at bound
    linarith
  rw [total, ← mul_div_assoc, le_div_iff₀ hp]
  exact (mul_le_mul_of_nonneg_right hs hp.le).trans_eq (by ring)

#print axioms slice_energy
#print axioms diagonal_trace
#print axioms diagonal_distance
end
end ArithmeticBroadcast
