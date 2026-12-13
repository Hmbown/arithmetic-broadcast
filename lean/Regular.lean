import Laminar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Trace

/-! Integer coefficients of a two-sided invariant projector in the regular
representation. Right translations on the orthogonal complement have trace
equal to the group order times a single entry of the projection matrix. -/
namespace ArithmeticBroadcast
open Equiv
open scoped InnerProductSpace
noncomputable section

namespace Regular
variable {G : Type} [Group G] [Fintype G]

def shift (g h : G) (v : EuclideanSpace ℂ G) : EuclideanSpace ℂ G :=
  WithLp.toLp 2 (fun x => v (g*x*h))

def Stable (W : Submodule ℂ (EuclideanSpace ℂ G)) : Prop :=
  ∀ v ∈ W, ∀ g h : G, shift g h v ∈ W

theorem shift_inner (g h : G) (v w : EuclideanSpace ℂ G) :
    ⟪shift g h v, shift g h w⟫_ℂ = ⟪v,w⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Equiv.sum_comp ((Equiv.mulLeft g).trans (Equiv.mulRight h))
    (fun x => ⟪v x,w x⟫_ℂ)

variable {W : Submodule ℂ (EuclideanSpace ℂ G)}

theorem orthogonal_stable (hs : Stable W) : Stable Wᗮ := by
  intro v hv g h
  rw [Submodule.mem_orthogonal] at hv ⊢
  intro u hu
  have hinv : shift g h (shift g⁻¹ h⁻¹ u) = u := by
    apply PiLp.ext
    intro x
    change u (g⁻¹ * (g*x*h) * h⁻¹) = u x
    simp [← mul_assoc]
  have := shift_inner g h (shift g⁻¹ h⁻¹ u) v
  rw [hinv] at this
  exact this.trans (hv _ (hs u hu _ _))

theorem shift_projection (hs : Stable W) (g h : G) (v : EuclideanSpace ℂ G) :
    W.starProjection (shift g h v) = shift g h (W.starProjection v) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · exact hs _ (W.starProjection_apply_mem v) g h
  · exact orthogonal_stable hs _
      (Submodule.sub_starProjection_mem_orthogonal (K := W) v) g h

/-- Right multiplication on indices is a left action on functions. -/
def action (hs : Stable W) : Representation ℂ G W where
  toFun g := {
    toFun := fun v => ⟨shift 1 g v.val, hs v.val v.property 1 g⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  }
  map_one' := by
    refine LinearMap.ext fun v => Subtype.ext (PiLp.ext fun x => ?_)
    change v.val (1*x*1) = v.val x
    simp
  map_mul' g h := by
    refine LinearMap.ext fun v => Subtype.ext (PiLp.ext fun x => ?_)
    change v.val (1*x*(g*h)) = v.val (1*(1*x*g)*h)
    simp [mul_assoc]

variable [DecidableEq G]

theorem projection_delta (hs : Stable W) (x g : G) :
    (W.starProjection (EuclideanSpace.single x 1)) (x*g) =
      (W.starProjection (EuclideanSpace.single 1 1)) g := by
  have he : EuclideanSpace.single x (1 : ℂ) = shift x⁻¹ 1 (EuclideanSpace.single 1 1) := by
    refine PiLp.ext fun y => ?_
    simp [shift, inv_mul_eq_one, eq_comm]
  rw [he, shift_projection hs]
  simp [shift]

theorem projection_conj (hs : Stable W) (x g : G) :
    (W.starProjection (EuclideanSpace.single 1 1)) (x*g*x⁻¹) =
      (W.starProjection (EuclideanSpace.single 1 1)) g := by
  have he : shift x x⁻¹ (EuclideanSpace.single 1 (1 : ℂ)) = EuclideanSpace.single 1 1 := by
    refine PiLp.ext fun y => ?_
    simp [shift, mul_inv_eq_one]
  have h := shift_projection hs x x⁻¹ (EuclideanSpace.single 1 1)
  rw [he] at h
  exact (congrArg (fun v : EuclideanSpace ℂ G => v g) h).symm

omit [Group G] in
theorem trace_diagonal (f : EuclideanSpace ℂ G →ₗ[ℂ] EuclideanSpace ℂ G) :
    LinearMap.trace ℂ _ f = ∑ x : G, f (EuclideanSpace.single x 1) x := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (EuclideanSpace.basisFun G ℂ).toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

/-- Transfer the restricted trace to the ambient coordinate basis. -/
theorem trace_action (hs : Stable W) (g : G) :
    LinearMap.trace ℂ W (action hs g) =
      (Fintype.card G : ℂ) * W.starProjection (EuclideanSpace.single 1 1) g := by
  let f := (action hs g).comp W.orthogonalProjectionOnto.toLinearMap
  have hf : f.comp W.subtype = action hs g := by
    refine LinearMap.ext fun v => ?_
    change action hs g (W.orthogonalProjectionOnto v.val) = action hs g v
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [← hf, LinearMap.trace_comp_comm' W.subtype f, trace_diagonal]
  calc
    _ = ∑ _ : G, W.starProjection (EuclideanSpace.single 1 1) g := by
      refine Finset.sum_congr rfl fun x _ => ?_
      change W.starProjection (EuclideanSpace.single x 1) (1*x*g) = _
      rw [one_mul, projection_delta hs]
    _ = _ := by simp

end Regular

open Regular in
/-- A class function in the integral group algebra representing t! times
the projection onto the good regular summands. -/
theorem regular_coefficients {t : ℕ}
    (W : Submodule ℂ (EuclideanSpace ℂ (Perm (Fin t))))
    (stable : ∀ v ∈ W, ∀ g h : Perm (Fin t),
      (WithLp.toLp 2 (fun x => v (g*x*h)) : EuclideanSpace ℂ (Perm (Fin t))) ∈ W)
    (integral : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (Perm (Fin t)) V) (g : Perm (Fin t)),
      ∃ z : ℤ, LinearMap.trace ℂ V (ρ g) = (z : ℂ)) :
    ∃ a : Perm (Fin t) → ℤ, central a ∧ (∀ p, (a p).natAbs ≤ t.factorial) ∧
      ∀ p, (a p : ℂ) = (t.factorial : ℂ) * Wᗮ.starProjection (EuclideanSpace.single 1 1) p := by
  have hs : Stable Wᗮ := orthogonal_stable (W := W) stable
  choose a ha using integral Wᗮ (action hs)
  have hc (p : Perm (Fin t)) : (a p : ℂ) =
      (t.factorial : ℂ) * Wᗮ.starProjection (EuclideanSpace.single 1 1) p := by
    rw [← ha p, trace_action, Fintype.card_perm, Fintype.card_fin]
  refine ⟨a, ?_, ?_, hc⟩
  · intro p q
    apply Int.cast_injective (α := ℂ)
    rw [hc, hc]
    exact congrArg ((t.factorial : ℂ) * ·) (projection_conj hs q p)
  · intro p
    have hcoord := (PiLp.norm_apply_le (Wᗮ.starProjection (EuclideanSpace.single 1 1)) p).trans
      (Wᗮ.norm_starProjection_apply_le _)
    have hnorm : ‖Wᗮ.starProjection (EuclideanSpace.single 1 1) p‖ ≤ 1 := by
      simpa using hcoord
    have bound : ((a p).natAbs : ℝ) ≤ (t.factorial : ℝ) := by
      rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs, ← Complex.norm_intCast,
        hc, norm_mul, Complex.norm_natCast]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) hnorm
    exact_mod_cast bound

#print axioms regular_coefficients
end
end ArithmeticBroadcast
