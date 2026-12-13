import Rank
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The scaled permutation test acts on the Euclidean space of all words.
Symmetry of integral coefficients under inversion gives self-adjointness.
A vector whose residual is killed therefore satisfies Pythagoras. -/
namespace ArithmeticBroadcast
open Finset Equiv
open scoped InnerProductSpace
noncomputable section
variable {S D : Type} [DecidableEq S] {t : ℕ}

/-- Symmetry comes for free from centrality in the symmetric group. -/
theorem central_inv {a : Perm (Fin t) → ℤ} (ha : central a) : ∀ p, a p⁻¹ = a p := by
  intro p
  obtain ⟨q, hq⟩ := isConj_iff.mp (Perm.isConj_of_cycleType_eq (Perm.cycleType_inv p).symm)
  rw [← hq]
  exact ha p q

theorem move_inv (A : Finset S) (p : Perm (Fin t)) (x : Grid S D t) :
    move A p⁻¹ (move A p x) = x := by
  funext s j
  by_cases h : s ∈ A <;> simp [move, h]

def moveEquiv (A : Finset S) (p : Perm (Fin t)) : Perm (Grid S D t) where
  toFun := move A p
  invFun := move A p⁻¹
  left_inv := move_inv A p
  right_inv := fun x => by simpa using (move_inv A p⁻¹ x)

def normalizedTest (A : Finset S) (a : Perm (Fin t) → ℤ) :
    EuclideanSpace ℂ (Grid S D t) →+ EuclideanSpace ℂ (Grid S D t) where
  toFun v := WithLp.toLp 2 (fun x => (t.factorial : ℂ)⁻¹ *
    slotMap A (fun p => (a p : ℂ)) v.ofLp x)
  map_zero' := by ext x; simp [slotMap]
  map_add' v w := by ext x; simp [slotMap, mul_add, Finset.sum_add_distrib]

theorem normalizedTest_apply (A : Finset S) (a : Perm (Fin t) → ℤ)
    (v : EuclideanSpace ℂ (Grid S D t)) (x : Grid S D t) :
    (normalizedTest A a v) x =
      (t.factorial : ℂ)⁻¹ * slotMap A (fun p => (a p : ℂ)) v.ofLp x := rfl

theorem normalizedTest_scaled (A : Finset S) (a : Perm (Fin t) → ℤ)
    (v : EuclideanSpace ℂ (Grid S D t)) (x : Grid S D t) :
    slotMap A (fun p => (a p : ℂ)) v.ofLp x =
      (t.factorial : ℂ) * (normalizedTest A a v) x := by
  rw [normalizedTest_apply, mul_inv_cancel_left₀ (by exact_mod_cast (Nat.factorial_pos t).ne')]

variable [Fintype S] [Fintype D]

theorem normalizedTest_adjoint (A : Finset S) (a : Perm (Fin t) → ℤ)
    (sym : ∀ p, a p⁻¹ = a p) (v w : EuclideanSpace ℂ (Grid S D t)) :
    ⟪normalizedTest A a v, w⟫_ℂ = ⟪v, normalizedTest A a w⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, normalizedTest_apply, slotMap, map_mul,
    map_intCast, map_inv₀, map_natCast, map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (Grid S D t)))]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun p => ?_
  refine Fintype.sum_equiv (moveEquiv A p) _ _ fun x => ?_
  simp only [Equiv.inv_apply, sym, moveEquiv, Equiv.coe_fn_mk, move_inv]
  ring

theorem normalizedTest_energy (A : Finset S) (a : Perm (Fin t) → ℤ)
    (sym : ∀ p, a p⁻¹ = a p) (v : EuclideanSpace ℂ (Grid S D t))
    (hkill : normalizedTest A a (v - normalizedTest A a v) = 0) :
    ‖v‖^2 = ‖v - normalizedTest A a v‖^2 + ‖normalizedTest A a v‖^2 := by
  have h := norm_add_sq (𝕜 := ℂ) (v - normalizedTest A a v) (normalizedTest A a v)
  rw [sub_add_cancel, ← normalizedTest_adjoint A a sym, hkill, inner_zero_left,
    map_zero, mul_zero, add_zero] at h
  exact h

#print axioms central_inv
#print axioms normalizedTest_scaled
#print axioms normalizedTest_energy
end
end ArithmeticBroadcast
