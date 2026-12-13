import Asymptotic
import Wires
import DualOpt

/-! The two-error theorem at every positive feasible packing price.
The packing can initially contain crossing sets. -/
namespace ArithmeticBroadcast
open Filter Topology Finset
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K]

theorem optimum_positive [Nonempty K] {ℓ : Option K → Option K → ℝ}
    (hℓ : ∀ u v, 0 ≤ ℓ u v) (hp : ∀ u v, u ≠ v → 0 < ℓ u v)
    {w : Finset (Option K) → ℝ}
    (opt : ∀ y, CutFeasible ℓ y → (∑ A, y A) ≤ (∑ A, w A)) :
    0 < ∑ A, w A := by
  obtain ⟨k⟩ := ‹Nonempty K›
  let pairs := univ.filter fun p : Option K × Option K => p.1 ≠ p.2
  have ne : pairs.Nonempty := ⟨(some k,none), by simp [pairs]⟩
  obtain ⟨p, h, hmin⟩ := exists_min_image pairs (fun q => ℓ q.1 q.2) ne
  have ht := hp p.1 p.2 (mem_filter.mp h).2
  let z (A : Finset (Option K)) := if A = {some k} then ℓ p.1 p.2 else 0
  have hz : CutFeasible ℓ z := by
    refine ⟨fun A => by unfold z; split <;> first | exact ht.le | exact le_rfl, ?_, ?_⟩
    · intro A hA
      have he : A ≠ {some k} := by rintro rfl; simp at hA
      exact ite_eq_right he
    · intro u v
      by_cases he : u = v
      · subst v; simpa [separates] using hℓ u u
      refine le_trans (b := ∑ A, z A) ?_ ?_
      · apply sum_le_sum
        intro A _
        split
        · exact le_rfl
        · unfold z; split <;> first | exact ht.le | exact le_rfl
      · simpa [z] using hmin (u,v) (mem_filter.mpr ⟨mem_univ _, he⟩)
  exact lt_of_lt_of_le (by simpa [z] using ht) (opt z hz)

variable {ℓ : Option K → Option K → ℝ} {w : Finset (Option K) → ℝ}
  {d b q : ℕ → ℕ} {ε : ℕ → ℝ}

/-- A single finite loss schedule works throughout the sequence. -/
theorem eventual_price (hw : CutFeasible ℓ w) (hp : 0 < ∑ A, w A)
    (hq : ∀ n, 1 ≤ q n) (he : ∀ n, 0 ≤ ε n) (he0 : Tendsto ε atTop (𝓝 0))
    (M : ∀ n, Scheme K (d n) (b n) (q n) (ε n)) :
    ∃ L : ℕ, ∀ᶠ n in atTop, (d n : ℝ) ≤
      2^(lossBits (d n) L (b n) (q n)) * (M n).price ℓ (∑ A, w A) := by
  obtain ⟨y,hy,total,lam⟩ := laminar_dual ℓ w hw
  let I := ↥(supportCuts y)
  have htotal := (support_total hy).trans total
  refine ⟨Fintype.card I, ?_⟩
  filter_upwards [eventual_small (Fintype.card I) ε he0] with n hn
  rw [← htotal]
  refine (M n).laminar_bound ℓ (fun i : I => i.val) (fun i => y i.val)
    (fun i j => lam _ _ (support_pos i) (support_pos j)) ?_ ?_
    (fun i => (support_pos i).le) (htotal.symm ▸ hp) ?_ (hq n) (he n) hn
  · intro i
    exact nonempty_iff_ne_empty.mpr (fun h => (support_pos i).ne' (hy.2.1 _ (.inl h)))
  · exact fun i h => (support_pos i).ne' (hy.2.1 _ (.inr h))
  · exact fun u v => (support_price hy u v).trans_le (hy.2.2 u v)

theorem price_rate (hw : CutFeasible ℓ w) (hp : 0 < ∑ A, w A)
    (hd : Tendsto d atTop atTop) (hq : ∀ n, 1 ≤ q n)
    (hb : Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 0))
    (he : ∀ n, 0 ≤ ε n) (he0 : Tendsto ε atTop (𝓝 0))
    (M : ∀ n, Scheme K (d n) (b n) (q n) (ε n)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (1-δ) * Real.log (d n) ≤ Real.log ((M n).price ℓ (∑ A, w A)) := by
  obtain ⟨L,H⟩ := eventual_price hw hp hq he he0 M
  exact broadcast_rate L d b q hd hq hb _ H δ hδ

theorem wire_rate (hw : CutFeasible ℓ w) (hp : 0 < ∑ A, w A)
    (hd : Tendsto d atTop atTop) (hq : ∀ n, 1 ≤ q n)
    (hb : Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 0))
    (he : ∀ n, 0 ≤ ε n) (he0 : Tendsto ε atTop (𝓝 0))
    (M : ∀ n, Scheme K (d n) (b n) (q n) (ε n)) (hc : ∀ n, 0 < (M n).count)
    (count : Tendsto (fun n => Real.log (M n).count / Real.log (d n)) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ j : Fin (M n).count, (∀ k, (M n).cost ℓ k ≤ (M n).cost ℓ j) ∧
      (1-δ) * Real.log (d n) * (∑ A, w A) ≤ (M n).cost ℓ j := by
  obtain ⟨L,H⟩ := eventual_price hw hp hq he he0 M
  let : ∀ n, Nonempty (Fin (M n).count) := fun n => ⟨⟨0,hc n⟩⟩
  have rate := max_cost_rate L d b q hd hq hb (fun n => Fin (M n).count)
    (fun n j => (M n).cost ℓ j / (∑ A, w A)) H (by simpa using count) δ hδ
  filter_upwards [rate] with n hn
  obtain ⟨j, hmax, hj⟩ := hn
  exact ⟨j, (fun k => (div_le_div_iff_of_pos_right hp).mp (hmax k)),
    (le_div_iff₀ hp).mp hj⟩

#print axioms optimum_positive
#print axioms price_rate
#print axioms wire_rate
end
end ArithmeticBroadcast
