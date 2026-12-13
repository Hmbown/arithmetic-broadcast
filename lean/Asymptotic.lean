import Loss
import Charge
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! The finite dyadic loss is negligible on the logarithmic scale, even
if the applicable precision regime changes arbitrarily often. -/
namespace ArithmeticBroadcast
open Filter Topology
noncomputable section

private def heightFactor (L : ℕ) : ℝ := (2 + 8 * (L:ℝ)) * (2 / Real.log 2)

private theorem heightFactor_bound {d L : ℕ} (hd : 2 ≤ d) (hL : 4*L ≤ d) :
    (paperHeight d (4*L*d^3) L : ℝ) ≤ heightFactor L * Real.log d := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have htwo := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have h := paperHeight_rate (Nat.succ_pos (Nat.log 2 d))
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).le hL rfl
  have hlog := Real.log_le_log (show (0:ℝ) < 2 ^ Nat.log 2 d by positivity)
    (show (2:ℝ) ^ Nat.log 2 d ≤ (d:ℝ) by
      exact_mod_cast Nat.pow_log_le_self 2 (show d ≠ 0 by omega))
  rw [Real.log_pow] at hlog
  calc
    _ ≤ (2 + 8 * (L:ℝ)) * ((Nat.log 2 d:ℝ) + 1) := by exact_mod_cast h
    _ ≤ _ := by
      rw [heightFactor, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_mul_eq_mul_div, le_div_iff₀ htwo]
      linarith only [hlog, Real.log_le_log (by norm_num) hd']

private theorem loss_bound {d L b q : ℕ}
    (hd : 2 ≤ d) (hL : 4*L ≤ d) (hq : 1 ≤ q) (hb : (b:ℝ) / q ≤ 1/2) :
    (lossBits d L b q : ℝ) ≤ (40*(L:ℝ)+1) +
      (8 * heightFactor L) * ((b:ℝ) / q) * Real.log d := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast (show 1 < d by omega))
  have hc : 0 < heightFactor L := by
    have htwo := Real.log_pos (show (1:ℝ) < 2 by norm_num)
    unfold heightFactor
    positivity
  unfold lossBits
  split
  next h =>
    have hq'' : (q:ℝ) ≤ (b:ℝ) + 2 * (paperHeight d (4*L*d^3) L : ℝ) := by exact_mod_cast h
    have hcap : (q:ℝ) ≤ 4 * heightFactor L * Real.log d := by
      linarith only [hq'', (div_le_iff₀ hq').mp hb, heightFactor_bound hd hL]
    have hmul := mul_le_mul_of_nonneg_left hcap (show 0 ≤ (b:ℝ) / q by positivity)
    rw [div_mul_cancel₀ _ hq'.ne'] at hmul
    push_cast
    linarith only [hmul, show (0:ℝ) ≤ L by positivity]
  next =>
    push_cast
    exact le_trans (le_add_of_nonneg_right (by norm_num)) (le_add_of_nonneg_right (by positivity))

theorem lossBits_rate (L : ℕ) (d b q : ℕ → ℕ)
    (hd : Tendsto d atTop atTop) (hq : ∀ n, 1 ≤ q n)
    (hb : Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 0)) :
    Tendsto (fun n => (lossBits (d n) L (b n) (q n) : ℝ) / Real.log (d n)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n => Real.log (d n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hd)
  have hsum := ((tendsto_const_nhds (x := 40*(L:ℝ)+1)).div_atTop hlog).add
    (hb.const_mul (8 * heightFactor L))
  rw [mul_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · filter_upwards [hlog.eventually (eventually_gt_atTop 0)] with n hn
    exact div_nonneg (Nat.cast_nonneg _) hn.le
  · filter_upwards [hd.eventually (eventually_ge_atTop 2),
      hd.eventually (eventually_ge_atTop (4*L)), hlog.eventually (eventually_gt_atTop 0),
      hb.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n h2 h4 hn he
    apply (div_le_iff₀ hn).mpr
    rw [add_mul, div_mul_cancel₀ _ hn.ne']
    exact loss_bound h2 h4 (hq n) he.le

theorem broadcast_rate (L : ℕ) (d b q : ℕ → ℕ)
    (hd : Tendsto d atTop atTop) (hq : ∀ n, 1 ≤ q n)
    (hb : Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 0))
    (R : ℕ → ℝ)
    (bound : ∀ᶠ n in atTop, (d n : ℝ) ≤ 2^(lossBits (d n) L (b n) (q n)) * R n)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, (1-δ) * Real.log (d n) ≤ Real.log (R n) := by
  have tend := (lossBits_rate L d b q hd hq hb).mul_const (Real.log 2)
  rw [zero_mul] at tend
  filter_upwards [bound, hd.eventually (eventually_gt_atTop 1),
    tend.eventually (gt_mem_nhds hδ)] with n h hn hsmall
  have hlarge : (1:ℝ) < d n := by exact_mod_cast hn
  have hd' : (0:ℝ) < d n := zero_lt_one.trans hlarge
  have hR : 0 < R n := pos_of_mul_pos_right (hd'.trans_le h) (by positivity)
  have price := Real.log_le_log hd' h
  rw [Real.log_mul (by positivity) hR.ne', Real.log_pow] at price
  rw [div_mul_eq_mul_div, div_lt_iff₀ (Real.log_pos hlarge)] at hsmall
  linarith only [price, hsmall]

theorem eventual_small (L : ℕ) (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ε n * 2^(20*L) ≤ 1 := by
  have h := he.mul_const ((2:ℝ)^(20*L))
  rw [zero_mul] at h
  exact (h.eventually (gt_mem_nhds zero_lt_one)).mono (fun _ hx => hx.le)

/-- Cost is expressed in nats divided by the total cut weight. The index
type may change with n, including the number of summands. -/
theorem max_cost_rate (L : ℕ) (d b q : ℕ → ℕ)
    (hd : Tendsto d atTop atTop) (hq : ∀ n, 1 ≤ q n)
    (hb : Tendsto (fun n => (b n : ℝ) / q n) atTop (𝓝 0))
    (J : ℕ → Type) [∀ n, Fintype (J n)] [∀ n, Nonempty (J n)]
    (cost : ∀ n, J n → ℝ)
    (bound : ∀ᶠ n in atTop, (d n : ℝ) ≤ 2^(lossBits (d n) L (b n) (q n)) *
      ∑ j, Real.exp (cost n j))
    (count : Tendsto (fun n => Real.log (Fintype.card (J n)) / Real.log (d n)) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ j : J n, (∀ k, cost n k ≤ cost n j) ∧
      (1-δ) * Real.log (d n) ≤ cost n j := by
  have half := half_pos hδ
  have rate := broadcast_rate L d b q hd hq hb
    (fun n => ∑ j, Real.exp (cost n j)) bound (δ/2) half
  filter_upwards [rate, hd.eventually (eventually_gt_atTop 1),
    count.eventually (gt_mem_nhds half)] with n hr hn hcount
  obtain ⟨j, hj, hprice⟩ := sum_exp_le_count_mul_max (cost n)
  refine ⟨j, hj, ?_⟩
  have hlarge : (1:ℝ) < d n := by exact_mod_cast hn
  rw [div_lt_iff₀ (Real.log_pos hlarge)] at hcount
  have hpos : 0 < ∑ j, Real.exp (cost n j) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hcard : (0:ℝ) < Fintype.card (J n) := by exact_mod_cast Fintype.card_pos
  have hlog := Real.log_le_log hpos hprice
  rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith only [hr, hcount, hlog]

#print axioms eventual_small
#print axioms max_cost_rate
#print axioms lossBits_rate
#print axioms broadcast_rate
end
end ArithmeticBroadcast
