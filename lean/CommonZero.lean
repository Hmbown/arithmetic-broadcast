import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Fewer equations than variables cannot isolate the origin over ℂ.
Killing variables one by one produces a chain of primes in the ideal
of the origin. The Nullstellensatz identifies that ideal as a minimal
prime if the origin is the only common zero, contradicting Krull's
height theorem. -/
namespace ArithmeticBroadcast
open MvPolynomial Finset
noncomputable section
variable {σ : Type} [DecidableEq σ]

private def zeroVars (s : Finset σ) : σ → MvPolynomial σ ℂ :=
  fun i => if i ∈ s then 0 else X i

private def coordinateIdeal (s : Finset σ) : Ideal (MvPolynomial σ ℂ) :=
  RingHom.ker (aeval (R := ℂ) (zeroVars s))

private instance coordinatePrime (s : Finset σ) : (coordinateIdeal s).IsPrime :=
  RingHom.ker_isPrime (aeval (R := ℂ) (zeroVars s))

private theorem coordinate_step {s : Finset σ} {i : σ} (hi : i ∉ s) :
    coordinateIdeal s < coordinateIdeal (insert i s) := by
  constructor
  · intro p hp
    change aeval (zeroVars s) p = (0 : MvPolynomial σ ℂ) at hp
    change aeval (zeroVars (insert i s)) p = (0 : MvPolynomial σ ℂ)
    let φ := aeval (R := ℂ) (zeroVars (insert i s))
    have hφ : (fun j => φ (zeroVars s j)) = zeroVars (insert i s) := by
      funext j
      by_cases hj : j ∈ s <;> simp [φ, zeroVars, hj]
    have h := comp_aeval_apply (zeroVars s) φ p
    rw [hp, map_zero, hφ] at h
    exact h.symm
  · intro h
    have hx : X i ∈ coordinateIdeal (insert i s) := by
      rw [coordinateIdeal, RingHom.mem_ker, aeval_X]
      simp [zeroVars]
    have hy := h hx
    rw [coordinateIdeal, RingHom.mem_ker, aeval_X, zeroVars, ite_eq_right hi] at hy
    exact X_ne_zero i hy

private theorem coordinate_ideal_height (s : Finset σ) :
    (s.card : ℕ∞) ≤ (coordinateIdeal s).height := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left ih 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime (coordinate_step hi))

private theorem origin_height [Fintype σ] :
    (Fintype.card σ : ℕ∞) ≤ (vanishingIdeal ℂ {(0 : σ → ℂ)}).height := by
  refine le_trans (by simpa using coordinate_ideal_height (univ : Finset σ) :
    (Fintype.card σ : ℕ∞) ≤ (coordinateIdeal (univ : Finset σ)).height) (Ideal.height_mono ?_)
  intro p hp
  change aeval (zeroVars univ) p = (0 : MvPolynomial σ ℂ) at hp
  rw [mem_vanishingIdeal_singleton_iff]
  let φ := aeval (R := ℂ) (0 : σ → ℂ)
  have hφ : (fun j => φ (zeroVars univ j)) = (0 : σ → ℂ) := by
    funext i
    simp [zeroVars]
  have h := comp_aeval_apply (zeroVars univ) φ p
  rw [hp, map_zero, hφ] at h
  exact h.symm

theorem common_zero {X J : Type} [Fintype X] [Fintype J] (f : J → MvPolynomial X ℂ)
    (h : ∀ j, MvPolynomial.eval (fun _ => 0) (f j) = 0)
    (lt : Fintype.card J < Fintype.card X) :
    ∃ x : X → ℂ, x ≠ 0 ∧ ∀ j, MvPolynomial.eval x (f j) = 0 := by
  classical
  by_contra hn
  have locus : zeroLocus ℂ (Ideal.span (Set.range f)) = {(0 : X → ℂ)} := by
    rw [zeroLocus_span]
    ext x
    constructor
    · intro hx
      by_contra hne
      exact hn ⟨x, hne, fun j => hx _ (Set.mem_range_self j)⟩
    · rintro (rfl : x = 0) _ ⟨j, rfl⟩
      exact h j
  have minimal : vanishingIdeal ℂ {(0 : X → ℂ)} ∈ (Ideal.span (Set.range f)).minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), locus,
      Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  have height := Ideal.height_le_ncard_of_mem_minimalPrimes_span (Set.finite_range f) minimal
  have bound : (Set.range f).ncard ≤ Fintype.card J := by
    rw [← Set.fintypeCard_eq_ncard]
    exact Fintype.card_range_le f
  apply not_le_of_gt lt
  refine le_trans ?_ bound
  exact_mod_cast (origin_height (σ := X)).trans height

#print axioms common_zero
end
end ArithmeticBroadcast
