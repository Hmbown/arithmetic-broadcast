import Certificate
import Survival
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Concrete Frobenius norms of the signed slot words on a grid of tensor
coordinates. The perturbation E is signed, so the input is U + E. -/
namespace ArithmeticBroadcast
open Finset
noncomputable section

variable {S D : Type} {t : ℕ}

def signedWord (U E : (S → D) → ℂ) (w : Fin t → Bool) : EuclideanSpace ℂ (Grid S D t) :=
  WithLp.toLp 2 (slotWord (fun j => if w j then E else U))

theorem signedWord_sum (t : ℕ) (U E : (S → D) → ℂ) :
    (∑ w : Fin t → Bool, signedWord U E w).ofLp = slotWord (t := t) (fun _ => U + E) := by
  rw [WithLp.ofLp_sum]
  funext x
  simp only [Finset.sum_apply, signedWord, WithLp.ofLp_toLp, slotWord]
  rw [← Fintype.prod_sum (κ := fun _ => Bool)
    (fun j b => (if b then E else U) (fun s => x s j))]
  simp [add_comm]

variable [Fintype S] [DecidableEq S] [Fintype D]

theorem slotWord_norm (f : Fin t → (S → D) → ℂ) :
    ‖(WithLp.toLp 2 (slotWord f) : EuclideanSpace ℂ (Grid S D t))‖ =
      ∏ j, ‖(WithLp.toLp 2 (f j) : EuclideanSpace ℂ (S → D))‖ := by
  let flip : Grid S D t ≃ (Fin t → S → D) :=
    ⟨fun x j i => x i j, fun x i j => x j i, fun _ => rfl, fun _ => rfl⟩
  rw [← sq_eq_sq₀ (norm_nonneg _) (prod_nonneg (fun j _ => norm_nonneg _)),
    EuclideanSpace.norm_sq_eq, ← prod_pow]
  simp only [EuclideanSpace.norm_sq_eq, slotWord, norm_prod, ← prod_pow]
  rw [Fintype.prod_sum (κ := fun _ => S → D) (fun j v => ‖f j v‖^2)]
  exact Equiv.sum_comp flip (fun x => ∏ j, ‖f j (x j)‖^2)

variable {σ ε : ℝ}

theorem signedWord_upper (U E : (S → D) → ℂ)
    (hU : ‖(WithLp.toLp 2 U : EuclideanSpace ℂ (S → D))‖ = σ)
    (hE : ‖(WithLp.toLp 2 E : EuclideanSpace ℂ (S → D))‖ ≤ σ * ε)
    (w : Fin t → Bool) :
    ‖signedWord U E w‖ ≤ σ^t * ε^(errors w) := by
  unfold signedWord
  rw [slotWord_norm]
  calc
    _ ≤ ∏ j, (σ * (if w j then ε else 1)) := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j _
      by_cases h : w j
      · simpa [h] using hE
      · simpa [h] using hU.le
    _ = _ := by
      rw [prod_mul_distrib, prod_ite]
      simp [errors]

theorem signedWord_lower (t : ℕ) (U E : (S → D) → ℂ)
    (hU : ‖(WithLp.toLp 2 U : EuclideanSpace ℂ (S → D))‖ = σ)
    (hE : ‖(WithLp.toLp 2 E : EuclideanSpace ℂ (S → D))‖ ≤ σ * ε) (he : ε ≤ 1) :
    σ^t * (1-ε)^t ≤ ‖∑ w : Fin t → Bool, signedWord U E w‖ := by
  have eq : (∑ w : Fin t → Bool, signedWord U E w) =
      WithLp.toLp 2 (slotWord (t := t) (fun _ => U + E)) :=
    WithLp.ofLp_injective 2 (signedWord_sum t U E)
  rw [eq, slotWord_norm, prod_const, card_univ, Fintype.card_fin, ← mul_pow]
  have hs := (norm_nonneg _).trans hU.le
  apply pow_le_pow_left₀ (mul_nonneg hs (sub_nonneg.mpr he))
  rw [WithLp.toLp_add]
  have h := norm_sub_norm_le (WithLp.toLp 2 U : EuclideanSpace ℂ (S → D))
    (-(WithLp.toLp 2 E : EuclideanSpace ℂ (S → D)))
  rw [sub_neg_eq_add, norm_neg, hU] at h
  rw [mul_sub, mul_one]
  exact (sub_le_sub_left hE _).trans h

theorem perturbed_bound (U E : (S → D) → ℂ)
    (hU : ‖(WithLp.toLp 2 U : EuclideanSpace ℂ (S → D))‖ = σ)
    (hE : ‖(WithLp.toLp 2 E : EuclideanSpace ℂ (S → D))‖ ≤ σ * ε) (he : ε ≤ 1) :
    ‖(WithLp.toLp 2 (U + E) : EuclideanSpace ℂ (S → D))‖ ≤ σ * 2 := by
  have hs := (norm_nonneg _).trans hU.le
  rw [WithLp.toLp_add, mul_two]
  exact (norm_add_le _ _).trans (add_le_add hU.le
    (hE.trans (mul_le_of_le_one_right hs he)))

/-- A shared label, with a constant complex coefficient on the diagonal. -/
def diagonal {d : ℕ} (a : ℂ) (x : S → Fin d) : ℂ :=
  if ∀ i j, x i = x j then a else 0

theorem diagonal_norm [Nonempty S] {d : ℕ} (a : ℂ) :
    ‖(WithLp.toLp 2 (diagonal a) : EuclideanSpace ℂ (S → Fin d))‖ = ‖a‖ * Real.sqrt d := by
  obtain ⟨i⟩ := ‹Nonempty S›
  let e : Fin d → S → Fin d := fun k _ => k
  have hinj : Function.Injective e := fun _ _ h => congrFun h i
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)),
    EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  change ∑ x : S → Fin d, ‖diagonal a x‖^2 = ‖a‖^2 * (d:ℝ)
  rw [← Fintype.sum_of_injective e hinj (fun _ => ‖a‖^2)
    (fun x => ‖diagonal a x‖^2) _ _]
  · simp [mul_comm]
  · intro x hx
    have h : ¬ ∀ k j, x k = x j := fun h => hx ⟨x i, funext (h i)⟩
    simp [diagonal, h]
  · intro k
    simp [diagonal, e]

#print axioms perturbed_bound
#print axioms diagonal_norm
#print axioms slotWord_norm
#print axioms signedWord_upper
#print axioms signedWord_lower
end
end ArithmeticBroadcast
