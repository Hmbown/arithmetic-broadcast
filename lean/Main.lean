import Broadcast
import LP

/-! Theorem 1. One common label, a fixed finite set of sites, and arbitrary
pairwise wiring in each summand. The LP is solved before quantifying over
the approximation sequence. The second conclusion is the maximum-cost
bound for a subpolynomial number of summands. -/
namespace ArithmeticBroadcast
open Filter Topology
variable {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]

theorem arithmetic_broadcast (ℓ : Option K → Option K → ℝ)
    (hn : ∀ a b, 0 ≤ ℓ a b) (hp : ∀ a b, a ≠ b → 0 < ℓ a b) :
    ∃ C : ℝ, 0 < C ∧ IsWirePrice ℓ C ∧
    ∀ (d b q : ℕ → ℕ) (ε : ℕ → ℝ),
      Tendsto d atTop atTop → (∀ n, 1 ≤ q n) →
      Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 0) →
      (∀ n, 0 ≤ ε n) → Tendsto ε atTop (𝓝 0) →
    ∀ M : ∀ n, Scheme K (d n) (b n) (q n) (ε n),
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
        (1-δ) * Real.log (d n) ≤ Real.log ((M n).price ℓ C)) ∧
      ((∀ n, 0 < (M n).count) →
        Tendsto (fun n => Real.log (M n).count / Real.log (d n)) atTop (𝓝 0) →
        ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∃ j : Fin (M n).count,
          (∀ k, (M n).cost ℓ k ≤ (M n).cost ℓ j) ∧
          (1-δ) * Real.log (d n) * C ≤ (M n).cost ℓ j) := by
  obtain ⟨w,hw,opt,_⟩ := optimal_laminar_dual ℓ hn
  have hc := optimum_positive hn hp opt
  refine ⟨_, hc, isWirePrice_of_optimal hp hw hc opt, ?_⟩
  intro d b q ε hd hq hb he he0 M
  exact ⟨price_rate hw hc hd hq hb he he0 M, wire_rate hw hc hd hq hb he he0 M⟩

#print axioms arithmetic_broadcast
end ArithmeticBroadcast
