import CutPrice
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Convert a fractional wire charge to a bound for an integer product
of crossing dimensions. The natural logarithm and exponential cancel,
so changing the unit of log cost to bits leaves the product bound unchanged. -/
namespace ArithmeticBroadcast
open Finset

variable {I E J : Type} [Fintype I] [Fintype E] [Fintype J]

theorem charge_dimensions (crosses : I → E → Bool) (w : I → ℝ) (k : E → ℕ) (ℓ : E → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i, w i) (hk : ∀ e, 0 < k e)
    (hprice : ∀ e, (∑ i, if crosses i e then w i else 0) ≤ ℓ e) :
    ∃ i, ((∏ e, if crosses i e then k e else 1 : ℕ) : ℝ) ≤
      Real.exp ((∑ e, ℓ e * Real.log (k e)) / (∑ i, w i)) := by
  have hx (e : E) : 0 ≤ Real.log (k e) :=
    Real.log_nonneg (by exact_mod_cast hk e : (1 : ℝ) ≤ k e)
  obtain ⟨i, _, hi⟩ := exists_charged_cut crosses w (fun e => Real.log (k e)) ℓ hw hpos hx hprice
  refine ⟨i, ?_⟩
  have h := (le_div_iff₀ hpos).mpr ((mul_comm ..).trans_le hi)
  refine le_trans (le_of_eq ?_) (Real.exp_le_exp_of_le h)
  rw [crossingCapacity, Real.exp_sum, Nat.cast_prod]
  refine prod_congr rfl fun e _ => ?_
  have hp : (0 : ℝ) < k e := by exact_mod_cast hk e
  cases crosses i e <;> simp [Real.exp_log hp]

/-- The cut may vary with the summand. Sum integer products before casting. -/
theorem charge_family (crosses : I → E → Bool) (w : I → ℝ) (k : J → E → ℕ) (ℓ : E → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i, w i) (hk : ∀ j e, 0 < k j e)
    (hprice : ∀ e, (∑ i, if crosses i e then w i else 0) ≤ ℓ e) :
    ∃ assign : J → I, ((∑ j, ∏ e, if crosses (assign j) e then k j e else 1 : ℕ) : ℝ) ≤
      ∑ j, Real.exp ((∑ e, ℓ e * Real.log (k j e)) / (∑ i, w i)) := by
  choose assign h using fun j => charge_dimensions crosses w (k j) ℓ hw hpos (hk j) hprice
  refine ⟨assign, ?_⟩
  rw [Nat.cast_sum]
  exact sum_le_sum fun j _ => h j

/-- Apply to costs already divided by the total dual weight. -/
theorem sum_exp_le_count_mul_max [Nonempty J] (cost : J → ℝ) :
    ∃ j, (∀ k, cost k ≤ cost j) ∧
      ∑ k, Real.exp (cost k) ≤ Fintype.card J * Real.exp (cost j) := by
  obtain ⟨j, _, h⟩ := exists_max_image univ cost univ_nonempty
  refine ⟨j, fun k => h k (mem_univ k), ?_⟩
  have hs := sum_le_card_nsmul univ (fun k => Real.exp (cost k)) (Real.exp (cost j))
    (fun k hk => Real.exp_le_exp_of_le (h k hk))
  simpa only [card_univ, nsmul_eq_mul] using hs

#print axioms charge_dimensions
#print axioms charge_family
#print axioms sum_exp_le_count_mul_max
end ArithmeticBroadcast
