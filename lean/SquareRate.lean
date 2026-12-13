import Main
import Square

/-! Plug the exact price into the maximum-cost conclusion of Theorem 1. -/
namespace ArithmeticBroadcast
open Filter Topology

theorem square_rate {d b q : ℕ → ℕ} {ε : ℕ → ℝ}
    (hd : Tendsto d atTop atTop) (hq : ∀ n, 1 ≤ q n)
    (hb : Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 0))
    (he : ∀ n, 0 ≤ ε n) (he0 : Tendsto ε atTop (𝓝 0))
    (M : ∀ n, Scheme (Fin 4) (d n) (b n) (q n) (ε n)) (hc : ∀ n, 0 < (M n).count)
    (count : Tendsto (fun n => Real.log (M n).count / Real.log (d n)) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ j : Fin (M n).count,
      (1-δ) * Real.log (d n) * ((3 + Real.sqrt 2) / 2) ≤ (M n).cost squareLength j := by
  obtain ⟨C, _, hc', rate⟩ := arithmetic_broadcast squareLength square_nonneg square_pos
  rw [← hc'.unique square_price]
  filter_upwards [(rate d b q ε hd hq hb he he0 M).2 hc count δ hδ] with n hn
  obtain ⟨j, _, hj⟩ := hn
  exact ⟨j, hj⟩

#print axioms square_rate
end ArithmeticBroadcast
