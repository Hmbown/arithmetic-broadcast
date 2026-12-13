import SlotTest
import Dimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Survival of the perturbed diagonal

Use S = d^(t/2) as the norm scale. The two local geometric estimates are
inputs. The small-error-word input is squared so only natural powers occur.
In the paper notation m = 2*d³. We use t+1 ≤ d⁴ ≤ 2^(4d), which gives
(t+1)^(d*r) ≤ 2^t and suffices without logarithms.
-/

namespace ArithmeticBroadcast
open Finset

private theorem prefactor {t d r L : ℕ}
    (hL : 0 < L) (hr : 0 < r) (hrd : r * 2^(40 * L) ≤ d)
    (ht : t = 4 * L * d^3) :
    (t + 1)^(d*r) ≤ 2^t := by
  have hpow : 2^(40 * L) ≤ d :=
    (Nat.le_mul_of_pos_left _ hr).trans hrd
  have hrd' : r ≤ d := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans hrd
  have hLd : 4 * L < d := by
    have hn := Nat.lt_two_pow_self (n := 40*L)
    omega
  have hd : 0 < d := by omega
  have htd : t + 1 ≤ d^4 := by
    rw [ht, pow_succ d 3, Nat.mul_comm (d^3)]
    exact Nat.mul_lt_mul_of_pos_right hLd (Nat.pow_pos hd)
  have hbase : t + 1 ≤ 2^(4*d) := by
    rw [Nat.mul_comm 4 d, pow_mul]
    exact htd.trans (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)
  have hexp : 4*d*(d*r) ≤ t := by
    calc
      _ ≤ 4*d*(d*d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hrd')
      _ = 4 * d^3 := by ring
      _ ≤ 4 * L * d^3 := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hL)
      _ = t := ht.symm
  calc
    _ ≤ (2^(4*d))^(d*r) := Nat.pow_le_pow_left hbase _
    _ = 2^(4*d*(d*r)) := (pow_mul _ _ _).symm
    _ ≤ 2^t := Nat.pow_le_pow_right (by decide) hexp

/-- Both geometric estimates yield a common per-word bound S/2^(4t).
The first input is for fewer than d³ errors, after dropping ε^(2j).
The second is for at least d³ errors. -/
theorem word_decay {t d r L : ℕ} {ε S x : ℝ}
    (hL : 0 < L) (hr : 0 < r) (hrd : r * 2^(40 * L) ≤ d)
    (ht : t = 4 * L * d^3) (hε : 0 ≤ ε) (he : ε * 2^(20*L) ≤ 1)
    (hS : 0 < S) (hx : 0 ≤ x)
    (h : x^2 ≤ S^2 * 2^t * ((t:ℝ)+1)^(d*r) * ((r:ℝ)/d)^(d^3)
      ∨ x ≤ S * ε^(d^3)) :
    x * 2^(4*t) ≤ S := by
  rcases h with h | h
  · have hd : 0 < (d:ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le (Nat.mul_pos hr (Nat.two_pow_pos _)) hrd
    have hp : ((t:ℝ)+1)^(d*r) ≤ 2^t := by
      exact_mod_cast prefactor hL hr hrd ht
    have hbase : (r:ℝ)/d * 2^(40*L) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd, one_mul]
      exact_mod_cast hrd
    have hsmall : ((r:ℝ)/d)^(d^3) * 2^(10*t) ≤ 1 := by
      rw [show 10*t = (40*L)*d^3 by rw [ht]; ring,
        pow_mul, ← mul_pow]
      exact pow_le_one₀ (by positivity) hbase
    apply (sq_le_sq₀ (by positivity) hS.le).mp
    calc
      _ = x^2 * (2:ℝ)^(8*t) := by
        rw [mul_pow, ← pow_mul, show 4*t*2 = 8*t by omega]
      _ ≤ (S^2 * 2^t * 2^t * ((r:ℝ)/d)^(d^3)) * 2^(8*t) := by
        exact mul_le_mul_of_nonneg_right
          (h.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity))) (by positivity)
      _ = S^2 * (((r:ℝ)/d)^(d^3) * 2^(10*t)) := by
        rw [show 10*t = t + t + 8*t by omega, pow_add, pow_add]
        ring
      _ ≤ S^2 := mul_le_of_le_one_right (by positivity) hsmall
  · have hsmall : ε^(d^3) * 2^(5*t) ≤ 1 := by
      rw [show 5*t = (20*L)*d^3 by rw [ht]; ring,
        pow_mul, ← mul_pow]
      exact pow_le_one₀ (by positivity) he
    calc
      _ ≤ S * ε^(d^3) * 2^(5*t) :=
        mul_le_mul h (pow_le_pow_right₀ (by norm_num) (by omega))
          (by positivity) (by positivity)
      _ ≤ S := by rw [mul_assoc]; exact mul_le_of_le_one_right hS.le hsmall

variable {V I : Type} [NormedAddCommGroup V]

/-- A Boolean word marks the slots occupied by the error. Additivity is
enough for the triangle estimate, including signed expansion terms. -/
theorem cut_loss {t : ℕ} {S : ℝ}
    (P : V →+ V) (Y : (Fin t → Bool) → V)
    (h : ∀ w, ‖Y w - P (Y w)‖ * 2^(4*t) ≤ S) :
    ‖(∑ w, Y w) - P (∑ w, Y w)‖ * 2^(3*t) ≤ S := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^t by positivity)
  rw [mul_assoc, ← pow_add, show 3*t+t = 4*t by omega]
  calc
    _ ≤ (∑ w, ‖Y w - P (Y w)‖) * 2^(4*t) :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ _w : Fin t → Bool, S := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun w _ => h w)
    _ = S * 2^t := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

private theorem strict_margin {t d L : ℕ} {S ε : ℝ}
    (hL : 0 < L) (hd : 0 < d)
    (ht : t = 4 * L * d^3) (he : ε * 2^(20*L) ≤ 1)
    (hε : 0 ≤ ε) (hS : 0 < S) :
    (L:ℝ)*S < (S*(1-ε)^t)*2^(3*t) := by
  have he' : 1 ≤ (1-ε)*2 := by
    have hpow : (2:ℝ) ≤ 2^(20*L) := by
      simpa only [pow_one] using pow_le_pow_right₀
        (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ 20*L by omega)
    linarith [mul_le_mul_of_nonneg_left hpow hε]
  have hprod : (1:ℝ) ≤ (1-ε)^t * 2^t := by
    rw [← mul_pow]
    simpa using pow_le_pow_left₀ (zero_le_one' ℝ) he' t
  have hLt : L ≤ 2*t := by
    have hu := Nat.le_mul_of_pos_right (4*L) (Nat.pow_pos (n := 3) hd)
    omega
  have hLpow : (L:ℝ) < 2^(2*t) := by
    exact_mod_cast Nat.lt_of_le_of_lt hLt Nat.lt_two_pow_self
  calc
    _ < S * 2^(2*t) := by rw [mul_comm]; exact mul_lt_mul_of_pos_left hLpow hS
    _ ≤ S * ((1-ε)^t * 2^t) * 2^(2*t) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hS.le hprod) (by positivity)
    _ = _ := by rw [show 3*t = t+2*t by omega, pow_add]; ring

/-- The per-word alternative coming from compression in the few-error
case and contractivity of the bad projection in the many-error case. -/
def WordBound (t d r : ℕ) (S ε x : ℝ) : Prop :=
  x^2 ≤ S^2 * 2^t * ((t:ℝ)+1)^(d*r) * ((r:ℝ)/d)^(d^3)
  ∨ x ≤ S * ε^(d^3)

/-- The exact small-loss hypothesis used by joint_nonzero. -/
theorem small_loss {t d r L : ℕ} {S ε : ℝ} (cuts : List I)
    (P : I → V →+ V) (Y : (Fin t → Bool) → V)
    (hlen : cuts.length = L) (hL : 0 < L) (hr : 0 < r) (hrd : r * 2^(40 * L) ≤ d)
    (ht : t = 4 * L * d^3) (hε : 0 ≤ ε) (he : ε * 2^(20*L) ≤ 1)
    (hS : 0 < S) (lower : S * (1-ε)^t ≤ ‖∑ w, Y w‖)
    (localBound : ∀ i w, WordBound t d r S ε ‖Y w - P i (Y w)‖) :
    (cuts.map fun i => ‖(∑ w, Y w) - P i (∑ w, Y w)‖).sum < ‖∑ w, Y w‖ := by
  have hd := Nat.lt_of_lt_of_le (Nat.mul_pos hr (Nat.two_pow_pos _)) hrd
  have hcut (i : I) : ‖(∑ w, Y w) - P i (∑ w, Y w)‖ ≤ S / 2^(3*t) := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact cut_loss (P i) Y (fun w =>
      word_decay hL hr hrd ht hε he hS (norm_nonneg _) (localBound i w))
  refine lt_of_le_of_lt (List.sum_le_length_nsmul _ (S / 2^(3*t)) ?_) ?_
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hcut i
  · rw [List.length_map, hlen, nsmul_eq_mul, ← mul_div_assoc]
    apply lt_of_lt_of_le _ lower
    exact (div_lt_iff₀ (by positivity)).mpr (strict_margin hL hd ht he hε hS)

theorem perturbed_survival {t d r L : ℕ} {S ε : ℝ} (cuts : List I)
    (P : I → V →+ V) (Y : (Fin t → Bool) → V)
    (hlen : cuts.length = L) (hL : 0 < L) (hr : 0 < r) (hrd : r * 2^(40 * L) ≤ d)
    (ht : t = 4 * L * d^3) (hε : 0 ≤ ε) (he : ε * 2^(20*L) ≤ 1)
    (hS : 0 < S) (lower : S * (1-ε)^t ≤ ‖∑ w, Y w‖)
    (localBound : ∀ i w, WordBound t d r S ε ‖Y w - P i (Y w)‖)
    (lip : ∀ i x y, ‖P i x - P i y‖ ≤ ‖x - y‖) :
    run (fun i x => P i x) cuts (∑ w, Y w) ≠ 0 :=
  joint_nonzero _ lip _ _ (small_loss cuts P Y hlen hL hr hrd ht hε he hS lower localBound)


/-- In the binary expansion, true marks a slot occupied by -E. -/
def errors {t : ℕ} (w : Fin t → Bool) := (univ.filter fun k => w k).card

/-- Compression is needed only on words with fewer than d³ errors.
The dimension bound itself follows from the spanning family in Dimension. -/
theorem survival_from_compression (K : Type*) [Field K]
    {t d r L : ℕ} {S ε : ℝ} (cuts : List I)
    (P : I → V →+ V) (Y : (Fin t → Bool) → V)
    (hlen : cuts.length = L) (hL : 0 < L) (hr : 0 < r) (hrd : r * 2^(40 * L) ≤ d)
    (ht : t = 4 * L * d^3) (hε : 0 ≤ ε) (he : ε * 2^(20*L) ≤ 1)
    (hS : 0 < S) (lower : S * (1-ε)^t ≤ ‖∑ w, Y w‖)
    (upper : ∀ w, ‖Y w‖ ≤ S * ε^(errors w))
    (lip : ∀ i x y, ‖P i x - P i y‖ ≤ ‖x - y‖)
    (bad : ∀ i x, ‖x - P i x‖ ≤ ‖x‖)
    (energy : ∀ i w, errors w < d^3 →
      ‖Y w - P i (Y w)‖^2 ≤ ‖Y w‖^2 *
        ((Module.finrank K (slotSpan K (t-errors w) (2*d^3-errors w) d r) : ℝ) /
          (d : ℝ)^(t-errors w))) :
    run (fun i x => P i x) cuts (∑ w, Y w) ≠ 0 := by
  have hd := Nat.lt_of_lt_of_le (Nat.mul_pos hr (Nat.two_pow_pos _)) hrd
  have hr' : r ≤ d := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans hrd
  have ht' : 4*d^3 ≤ t := by
    rw [ht]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hL)
  have he' : ε ≤ 1 := (le_mul_of_one_le_right hε
    (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := 20*L))).trans he
  refine perturbed_survival cuts P Y hlen hL hr hrd ht hε he hS lower ?_ lip
  intro i w
  by_cases hj : errors w < d^3
  · left
    have hw := (upper w).trans (mul_le_of_le_one_right hS.le
      (pow_le_one₀ hε he' (n := errors w)))
    have hf := slot_span_fraction K (a := 2*d^3-errors w) (n := t-errors w)
      hd hr' (show d^3 ≤ 2*d^3-errors w by omega) (by omega) (Nat.sub_le t (errors w))
    refine (energy i w hj).trans ?_
    calc
      _ ≤ S^2 * (2^t * ((t:ℝ)+1)^(d*r) * ((r:ℝ)/d)^(d^3)) :=
        mul_le_mul ((sq_le_sq₀ (norm_nonneg _) hS.le).mpr hw) hf (by positivity) (sq_nonneg S)
      _ = _ := by ring
  · right
    exact ((bad i _).trans (upper w)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε he' (le_of_not_gt hj)) hS.le)

#print axioms perturbed_survival
#print axioms survival_from_compression
end ArithmeticBroadcast
