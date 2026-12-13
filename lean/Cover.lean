import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Finite covering LP duality via strong separation. A separating functional
would give feasible nonnegative dual weights of strictly larger total cost. -/
namespace ArithmeticBroadcast
open Finset
noncomputable section
variable {I F : Type} [Fintype I] [Fintype F]

namespace Cover

def budget (ℓ : F → ℝ) (C : ℝ) : Set (F → ℝ) :=
  {x | 0 ≤ x ∧ ∑ e, x e * ℓ e ≤ C}

theorem convex_budget (ℓ : F → ℝ) (C : ℝ) : Convex ℝ (budget ℓ C) := by
  intro x hx y hy a b ha hb hab
  refine ⟨add_nonneg (smul_nonneg ha hx.1) (smul_nonneg hb hy.1), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, sum_add_distrib,
    ← Finset.mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
    (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by rw [← add_mul, hab, one_mul])

theorem compact_budget (ℓ : F → ℝ) (C : ℝ) (hℓ : ∀ e, 0 < ℓ e) :
    IsCompact (budget ℓ C) := by
  refine (isCompact_Icc (a := (0 : F → ℝ)) (b := fun e => C / ℓ e)).of_isClosed_subset ?_ ?_
  · unfold budget
    rw [Set.ofPred_and]
    exact isClosed_Ici.inter (isClosed_le
      (continuous_finsetSum _ fun e _ => (continuous_apply e).mul continuous_const) continuous_const)
  · intro x hx
    refine ⟨hx.1, fun e => (le_div_iff₀ (hℓ e)).mpr ?_⟩
    exact (single_le_sum (f := fun j => x j * ℓ j)
      (fun j _ => mul_nonneg (hx.1 j) (hℓ j).le) (mem_univ e)).trans hx.2

def coverMap (M : I → F → ℝ) : (F → ℝ) →ₗ[ℝ] (I → ℝ) where
  toFun x i := ∑ e, x e * M i e
  map_add' x y := by funext i; simp [add_mul, sum_add_distrib]
  map_smul' a x := by funext i; simp [mul_assoc, Finset.mul_sum]

omit [Fintype I] in
theorem continuous_coverMap (M : I → F → ℝ) : Continuous (coverMap M) := by
  exact continuous_pi fun i =>
    continuous_finsetSum _ fun e _ => (continuous_apply e).mul continuous_const

variable [DecidableEq I]

theorem coefficients (f : StrongDual ℝ (I → ℝ)) (x : I → ℝ) :
    f x = ∑ i, f (Pi.single i 1) * x i := by
  have h : x = ∑ i, x i • (Pi.single i (1 : ℝ) : I → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = f (∑ i, x i • (Pi.single i (1 : ℝ) : I → ℝ)) := congrArg f h
    _ = _ := by simp [map_sum, mul_comm]

omit [Fintype I] in
theorem coefficients_nonneg (f : StrongDual ℝ (I → ℝ)) (v : ℝ)
    (hv : ∀ b ∈ Set.Ici (1 : I → ℝ), v < f b) (i : I) :
    0 ≤ f (Pi.single i 1) := by
  by_contra! h
  let a := (f 1 - v) / (-f (Pi.single i 1))
  have ha : 0 < a := div_pos (sub_pos.mpr (hv 1 Set.self_mem_Ici)) (neg_pos.mpr h)
  have h' := hv (1 + a • Pi.single i 1)
    (Set.mem_Ici.mpr (le_add_of_nonneg_right (smul_nonneg ha.le (Pi.single_nonneg.mpr zero_le_one))))
  rw [map_add, map_smul, smul_eq_mul] at h'
  have he : a * (-f (Pi.single i 1)) = f 1 - v := div_mul_cancel₀ _ (neg_ne_zero.mpr h.ne)
  linarith

end Cover
open Cover

theorem primal_of_dual_bound (M : I → F → ℝ) (ℓ : F → ℝ) (C : ℝ)
    (hℓ : ∀ e, 0 < ℓ e) (hC : 0 < C)
    (bound : ∀ y : I → ℝ, (∀ i, 0 ≤ y i) → (∀ e, ∑ i, y i * M i e ≤ ℓ e) → ∑ i, y i ≤ C) :
    ∃ x : F → ℝ, (∀ e, 0 ≤ x e) ∧ (∀ i, 1 ≤ ∑ e, x e * M i e) ∧ ∑ e, x e * ℓ e ≤ C := by
  classical
  by_contra h
  have disj : Disjoint (coverMap M '' budget ℓ C) (Set.Ici (1 : I → ℝ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hM
    exact h ⟨x, hx.1, hM, hx.2⟩
  obtain ⟨f,u,v,hu,huv,hv⟩ := geometric_hahn_banach_compact_closed
    ((convex_budget ℓ C).linear_image (coverMap M))
    ((compact_budget ℓ C hℓ).image (continuous_coverMap M))
    (convex_Ici _) isClosed_Ici disj
  have h0 : 0 < u := by
    have hm : (0 : F → ℝ) ∈ budget ℓ C := ⟨le_rfl, by simpa using hC.le⟩
    simpa using hu _ ⟨0, hm, rfl⟩
  let y (i : I) := f (Pi.single i 1)
  have hy (i : I) : 0 ≤ y i := coefficients_nonneg f v hv i
  have edge (e : F) : C / ℓ e * (∑ i, y i * M i e) < u := by
    let x : F → ℝ := Pi.single e (C / ℓ e)
    have hx : x ∈ budget ℓ C := by
      refine ⟨Pi.single_nonneg.mpr (div_pos hC (hℓ e)).le, ?_⟩
      simp [x, Pi.single_apply, ite_mul, div_mul_cancel₀ C (hℓ e).ne']
    have eq (i : I) : coverMap M x i = C / ℓ e * M i e := by
      simp [coverMap, x, Pi.single_apply, ite_mul]
    have he := hu _ ⟨x, hx, rfl⟩
    rw [coefficients] at he
    simp only [eq] at he
    rw [Finset.mul_sum]
    simpa only [y, mul_left_comm (C / ℓ e)] using he
  have feasible (e : F) : ∑ i, (C / u * y i) * M i e ≤ ℓ e := by
    simp only [mul_assoc, ← Finset.mul_sum]
    have ht := edge e
    rw [div_mul_eq_mul_div, div_lt_iff₀ (hℓ e)] at ht
    rw [div_mul_eq_mul_div, div_le_iff₀ h0, mul_comm (ℓ e)]
    exact ht.le
  have high : u < ∑ i, y i := by
    have h1 := huv.trans (hv 1 Set.self_mem_Ici)
    rw [coefficients] at h1
    simpa [y] using h1
  have low := bound (fun i => C / u * y i)
    (fun i => mul_nonneg (div_pos hC h0).le (hy i)) feasible
  rw [← Finset.mul_sum, div_mul_eq_mul_div, div_le_iff₀ h0] at low
  exact (mul_lt_mul_of_pos_left high hC).not_ge low

#print axioms primal_of_dual_bound
end
end ArithmeticBroadcast
