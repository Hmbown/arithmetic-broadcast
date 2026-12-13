import Clean
import ErrorCount
import Contraction
import Valuation

/-! Small denominators. The root is none, the other sites are some k.
This implication permits crossing cuts. -/
namespace ArithmeticBroadcast
variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I]

theorem small_denominator {d b q : ℕ} {ε : ℝ}
    (hq : 1 ≤ q) (hε : 0 ≤ ε) (he : ε ≤ 1/2)
    (A : I → Finset (Option K)) (hb : ∀ i, (A i).Nonempty) (root : ∀ i, none ∉ A i)
    (z g : (Option K → Fin d) → ℤ) (parts : I → (Option K → Fin d) → ℂ)
    (hz : ∀ v, (z v : ℂ) = ∑ i, parts i v)
    (n : I → ℕ) (e : ∀ i, Fin (n i) ≃ (↥(A i) → Fin d))
    (E : (Option K → Fin d) → ℂ)
    (hE : ‖(WithLp.toLp 2 E : EuclideanSpace ℂ (Option K → Fin d))‖ ≤ (2^b * Real.sqrt d)*ε)
    (input : diagonal ((2:ℂ)^b) + E = fun x => ((z x + 2^(b+q)*g x : ℤ) : ℂ)) :
    d ≤ 2*4^b * ∑ i, cutRank (e i) (parts i) := by
  have h := error_count hε he z g E hE input
  obtain ⟨s, hs, diag, off⟩ := clean_rows (fun x => z x + 2^(b+q)*g x) h.1 h.2
  refine hs.trans (Nat.mul_le_mul_left _ ?_)
  by_contra! small
  obtain ⟨x,hx,hzero⟩ := vanishing_contraction_sum s A hb root n e parts small
  apply no_common_contraction (X := ↥s) (K := K) b q hq
    (fun i u => z (restrictRow s i u)) (fun i u => g (restrictRow s i u)) diag off x hx
  intro i
  simp only [hz]
  exact hzero i

#print axioms small_denominator
end ArithmeticBroadcast
