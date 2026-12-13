import LocalTest
import Height

/-! The high-precision obstruction on the actual coordinate space. The
signed error E and the decomposition parts are scaled by 2^b. The only
projector hypothesis is the existence of local central coefficients for
each alphabet size. -/
namespace ArithmeticBroadcast
open Equiv
variable {I S : Type} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype I] [DecidableEq I]

theorem concrete_high {b q t d r : ℕ} {ε : ℝ}
    (hL : 0 < Fintype.card I) (hr : 0 < r) (hrd : r * 2^(40*Fintype.card I) ≤ d)
    (ht : t = 4 * Fintype.card I * d^3)
    (hε : 0 ≤ ε) (he : ε * 2^(20*Fintype.card I) ≤ 1)
    (A : I → Finset S)
    (lam : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i ∨ Disjoint (A i) (A j))
    (hb : ∀ i, (A i).Nonempty) (hc : ∀ i, ∃ s, s ∉ A i)
    (z g : (S → Fin d) → ℤ) (parts : I → (S → Fin d) → ℂ)
    (hz : ∀ v, (z v : ℂ) = ∑ i, parts i v)
    (n : I → ℕ) (e : ∀ i, Fin (n i) ≃ (↥(A i) → Fin d))
    (rank : ∀ i, cutRank (e i) (parts i) ≤ r)
    (E : (S → Fin d) → ℂ)
    (hE : ‖(WithLp.toLp 2 E : EuclideanSpace ℂ (S → Fin d))‖ ≤ (2^b * Real.sqrt d)*ε)
    (input : diagonal ((2:ℂ)^b) + E = fun x => ((z x + 2^(b+q)*g x : ℤ) : ℂ))
    (proj : ∀ N : ℕ, ∃ a : Perm (Fin t) → ℤ, SlotProjector (2*d^3) N r a) :
    q ≤ b + 2*paperHeight d t (Fintype.card I) := by
  have hd := Nat.lt_of_lt_of_le (Nat.mul_pos hr (Nat.two_pow_pos _)) hrd
  have he' : ε ≤ 1 := (le_mul_of_one_le_right hε
    (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := 20*Fintype.card I))).trans he
  have hU : ‖(WithLp.toLp 2 (diagonal ((2:ℂ)^b)) : EuclideanSpace ℂ (S → Fin d))‖ =
      (2:ℝ)^b * Real.sqrt d := by
    rw [diagonal_norm, norm_pow]
    simp
  have bound := perturbed_bound _ E hU hE he'
  rw [input, mul_right_comm] at bound
  obtain ⟨R, hv, height⟩ := scaled_height (b := b) (fun x => z x + 2^(b+q)*g x)
    bound (paperHeight_bound d t (Fintype.card I))
  choose a ha using fun i => proj (n i)
  have ht' : 0 < ((2:ℝ)^b * Real.sqrt d)^t := by positivity
  refine high_of_cut_ranks hL hr hrd ht rfl hε he ht' A a lam
    (fun i => (ha i).cl) (fun i => (ha i).coef) z g parts hz n e rank
    (fun i => (ha i).kill) hv height
    (fun i => normalizedTest (D := Fin d) (A i) (a i))
    (signedWord (diagonal ((2:ℂ)^b)) E) (fun v => v.ofLp)
    (fun v hv => WithLp.ofLp_injective 2 hv)
    (fun i => normalizedTest_scaled (A i) (a i)) ?_
    (signedWord_lower t _ E hU hE he') (signedWord_upper _ E hU hE) ?_ ?_ ?_
  · rw [signedWord_sum, input]
  · intro i x y
    rw [← map_sub]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [cut_pyth (e i) (ha i) (x-y)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · intro i x
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [cut_pyth (e i) (ha i) x]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · intro i w _
    exact cut_energy (e i) (ha i) (hb i) (hc i) hd ((2:ℂ)^b) E w

#print axioms concrete_high
end ArithmeticBroadcast
