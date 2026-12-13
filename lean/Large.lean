import Projector
import Concrete

/-! The finite large-modulus lemma, without a projector hypothesis.
The error E is signed and scaled by 2^b, as are the cut terms. -/
namespace ArithmeticBroadcast
open Equiv
variable {I S : Type} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype I] [DecidableEq I]

theorem large_modulus {b q t d r : ℕ} {ε : ℝ}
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
    : q ≤ b + 2*paperHeight d t (Fintype.card I) := by
  obtain ⟨a, ha⟩ := universal_projector t (2*d^3) r hr
  exact concrete_high hL hr hrd ht hε he A lam hb hc z g parts hz n e rank E hE input
    (fun N => ⟨a, ha N⟩)

#print axioms large_modulus
end ArithmeticBroadcast
