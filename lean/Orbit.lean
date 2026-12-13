import LocalTest
import Color

/-! Recover the universal test from one regular representation. Right
invariance in the group variable matches invariance of the slots of
a tensor. Inversion switches the orientation for the residual. -/
namespace ArithmeticBroadcast
open Finset Submodule Equiv
open scoped InnerProductSpace
noncomputable section
variable {t m r N : ℕ}
abbrev Slots (t : ℕ) := Perm (Fin t)
abbrev Reg (t : ℕ) := EuclideanSpace ℂ (Slots t)

def orbitSpace (t m r : ℕ) : Submodule ℂ (Reg t) :=
  span ℂ {v | ∃ s : Finset (Fin t), s.card = m ∧ ∃ c : Fin t → Fin r,
    ∀ p, colorFix s c p → ∀ x : Slots t, v (x*p) = v x}

theorem orbit_stable (v : Reg t) (hv : v ∈ orbitSpace t m r) (g h : Slots t) :
    (WithLp.toLp 2 (fun x => v (g*x*h)) : Reg t) ∈ orbitSpace t m r := by
  let shift : Reg t →ₗ[ℂ] Reg t :=
    { toFun := fun w => WithLp.toLp 2 (fun x => w (g*x*h))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  suffices H : orbitSpace t m r ≤ (orbitSpace t m r).comap shift from H hv
  apply span_le.mpr
  rintro w ⟨s, hs, c, hc⟩
  apply mem_comap.mpr
  apply subset_span
  refine ⟨s.map h.toEmbedding, by simpa using hs, c ∘ (h⁻¹ : Slots t), ?_⟩
  intro p hp x
  have hf : colorFix s c (h⁻¹ * p * h) := by
    constructor
    · intro i hi
      have hn : h i ∉ s.map h.toEmbedding := by simpa using hi
      rw [Perm.mul_apply, Perm.mul_apply, hp.1 _ hn]; simp
    · intro i
      simpa [Perm.mul_apply] using hp.2 (h i)
  change w (g * (x*p) * h) = w (g*x*h)
  simpa [mul_assoc] using hc _ hf (g*x*h)

def fixedSpan (t m N r : ℕ) : Submodule ℂ ((Fin t → Fin N) → ℂ) :=
  span ℂ {v | ∃ s : Finset (Fin t), s.card = m ∧ ∃ c : Fin t → Fin r,
    ∀ p, colorFix s c p → ∀ y, v (y ∘ p) = v y}

theorem orbit_eval {v : (Fin t → Fin N) → ℂ} (hv : v ∈ fixedSpan t m N r)
    (y : Fin t → Fin N) :
    (WithLp.toLp 2 (fun p : Slots t => v (y ∘ p)) : Reg t) ∈ orbitSpace t m r := by
  let ev : ((Fin t → Fin N) → ℂ) →ₗ[ℂ] Reg t :=
    { toFun := fun f => WithLp.toLp 2 (fun p : Slots t => f (y ∘ p))
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  suffices H : fixedSpan t m N r ≤ (orbitSpace t m r).comap ev from H hv
  apply span_le.mpr
  rintro w ⟨s, hs, c, hc⟩
  exact mem_comap.mpr (subset_span ⟨s, hs, c, fun p hp x => hc p hp (y ∘ x)⟩)

theorem orbit_average (v : (Fin t → Fin N) → ℂ) {u : Reg t}
    (hu : u ∈ orbitSpace t m r) :
    (fun y => ∑ p : Slots t, u p * v (y ∘ (p⁻¹ : Slots t))) ∈ fixedSpan t m N r := by
  let av : Reg t →ₗ[ℂ] ((Fin t → Fin N) → ℂ) :=
    { toFun := fun w y => ∑ p : Slots t, w p * v (y ∘ (p⁻¹ : Slots t))
      map_add' := by intros; funext; simp [add_mul, sum_add_distrib]
      map_smul' := by intros; funext; simp [mul_sum, mul_assoc] }
  suffices H : orbitSpace t m r ≤ (fixedSpan t m N r).comap av from H hu
  apply span_le.mpr
  rintro w ⟨s, hs, c, hc⟩
  apply mem_comap.mpr
  apply subset_span
  refine ⟨s, hs, c, ?_⟩
  intro p hp y
  change (∑ q : Slots t, w q * v ((y ∘ p) ∘ (q⁻¹ : Slots t))) = ∑ q : Slots t, w q * v (y ∘ (q⁻¹ : Slots t))
  symm
  refine Fintype.sum_equiv (Equiv.mulRight p) _ _ fun q => ?_
  change w q * v (y ∘ (q⁻¹ : Slots t)) = w (q*p) * v ((y ∘ p) ∘ ((q*p)⁻¹ : Slots t))
  rw [hc p hp, mul_inv_rev]
  congr 2
  funext j
  simp

#print axioms orbit_stable
#print axioms orbit_average
end
end ArithmeticBroadcast
