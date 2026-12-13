import Orbit
import Integral
import Regular
import SymSpan

/-! Existence of the integer projector, uniformly in the local dimension.
This proof uses the regular module and fixed spaces instead of a
classification of irreducible representations. -/
namespace ArithmeticBroadcast
open Equiv Submodule Finset
open scoped InnerProductSpace
noncomputable section

theorem universal_projector (t m r : ℕ) (hr : 0 < r) :
    ∃ a : Perm (Fin t) → ℤ, ∀ N, SlotProjector m N r a := by
  let W := orbitSpace t m r
  let δ : Reg t := EuclideanSpace.single 1 1
  obtain ⟨a, cl, bound, scaled⟩ := regular_coefficients W orbit_stable
    (fun _ _ _ _ ρ g => perm_trace_int ρ g)
  have nz : (t.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos t).ne'
  have geom (p : Slots t) :
      Wᗮ.starProjection δ p = (t.factorial : ℂ)⁻¹ * (a p : ℂ) := by
    rw [scaled p, inv_mul_cancel_left₀ nz]
  have normed : (WithLp.toLp 2 (fun p => (a p : ℂ)) : Reg t) ∈ Wᗮ := by
    have eq : (WithLp.toLp 2 (fun p => (a p : ℂ)) : Reg t) =
        (t.factorial : ℂ) • Wᗮ.starProjection δ := by
      apply PiLp.ext
      exact scaled
    rw [eq]
    exact Wᗮ.smul_mem _ (Wᗮ.starProjection_apply_mem _)
  refine ⟨a, fun N => ⟨cl, bound, ?_, ?_⟩⟩
  · intro v hv y
    rw [slotSpan_eq_fixed t m N r hr] at hv
    have hz := ((W.mem_orthogonal _).mp normed) _ (orbit_eval hv y)
    have hh := inner_eq_zero_symm.mp hz
    simpa only [PiLp.inner_apply, RCLike.inner_apply, WithLp.ofLp_toLp,
      map_intCast, mul_comm, Function.comp_def] using hh
  · intro v
    have bad : δ - Wᗮ.starProjection δ ∈ W := by
      rw [starProjection_orthogonal_val, sub_sub_cancel]
      exact W.starProjection_apply_mem _
    have av := orbit_average v bad
    rw [slotSpan_eq_fixed t m N r hr]
    unfold fixedSpan at av
    convert av using 1
    funext y
    have hδ : (∑ p : Slots t, δ p * v (y ∘ (p⁻¹ : Slots t))) = v y := by
      simp [δ, EuclideanSpace.single, PiLp.single_apply]
      rfl
    simp only [WithLp.ofLp_sub, Pi.sub_apply, sub_mul, sum_sub_distrib, hδ, geom,
      mul_assoc, ← Finset.mul_sum]
    congr 2
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun p => ?_
    simp [central_inv cl, Function.comp_def]

#print axioms universal_projector
end
end ArithmeticBroadcast
