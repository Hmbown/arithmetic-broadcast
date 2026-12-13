import Certificate
import Survival

/-! Connect the Hilbert-space estimates to the integer obstruction. The
coordinate view need not use the sup norm. Each test is N times the
corresponding additive projection in these coordinates. -/
namespace ArithmeticBroadcast
open Finset Equiv
variable {I S D V : Type} [DecidableEq S] [NormedAddCommGroup V] {t : ℕ}

theorem scaled_run (A : I → Finset S) (a : I → Perm (Fin t) → ℤ)
    (P : I → V →+ V) (view : V → Grid S D t → ℂ) (N : ℕ)
    (scaled : ∀ i v x, test A a i (view v) x = (N : ℂ) * view (P i v) x)
    (cuts : List I) (v : V) (x : Grid S D t) :
    run (test A a) cuts (view v) x =
      (N : ℂ)^cuts.length * view (run (fun i u => P i u) cuts v) x := by
  induction cuts generalizing x with
  | nil => simp [run]
  | cons i cuts ih =>
    change test A a i (run (test A a) cuts (view v)) x =
      (N : ℂ)^(cuts.length+1) * view (P i (run (fun j u => P j u) cuts v)) x
    rw [pow_succ, mul_assoc, ← scaled]
    simp only [test, slotMap, ih, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable [Fintype I] [DecidableEq I]

/-- The remaining geometric inputs concern individual cuts and unprojected
words. In particular no joint nonvanishing or polynomial witness is assumed.
Y uses scaled inputs throughout, so the norm scale T includes 2^(bt). -/
theorem high_of_local_estimates {b q H R m d r W N : ℕ} {ε T : ℝ}
    (hL : 0 < Fintype.card I) (hr : 0 < r) (hrd : r * 2^(40*Fintype.card I) ≤ d)
    (ht : t = 4 * Fintype.card I * d^3) (hm : m = 2*d^3)
    (hε : 0 ≤ ε) (he : ε * 2^(20*Fintype.card I) ≤ 1) (hT : 0 < T)
    (A : I → Finset S) (a : I → Perm (Fin t) → ℤ)
    (lam : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i ∨ Disjoint (A i) (A j))
    (cl : ∀ i, central (a i)) (weight : ∀ i, ∑ p, (a i p).natAbs ≤ W)
    (z g : (S → D) → ℤ) (parts : I → (S → D) → ℂ)
    (hz : ∀ v, (z v : ℂ) = ∑ i, parts i v)
    (kill : ∀ w : Fin t → Option I, ∀ i, m ≤ count w (some i) →
      test A a i (slotWord (fun j => (w j).elim (fun v => (g v : ℂ)) parts)) = 0)
    (hv : ∀ v, (z v + 2^(b+q)*g v).natAbs ≤ R)
    (height : W^(Fintype.card I) * R^t ≤ 2^((b+H)*t))
    (P : I → V →+ V) (Y : (Fin t → Bool) → V)
    (view : V → Grid S D t → ℂ) (detect : ∀ v, view v = 0 → v = 0) (hN : 0 < N)
    (scaled : ∀ i v x, test A a i (view v) x = (N : ℂ) * view (P i v) x)
    (input : view (∑ w, Y w) =
      slotWord (fun _ v => ((z v + 2^(b+q)*g v : ℤ) : ℂ)))
    (lower : T * (1-ε)^t ≤ ‖∑ w, Y w‖) (upper : ∀ w, ‖Y w‖ ≤ T * ε^(errors w))
    (lip : ∀ i x y, ‖P i x - P i y‖ ≤ ‖x - y‖)
    (bad : ∀ i x, ‖x - P i x‖ ≤ ‖x‖)
    (energy : ∀ i w, errors w < d^3 →
      ‖Y w - P i (Y w)‖^2 ≤ ‖Y w‖^2 *
        ((Module.finrank ℂ (slotSpan ℂ (t-errors w) (2*d^3-errors w) d r) : ℝ) /
          (d : ℝ)^(t-errors w))) :
    q ≤ b + 2*H := by
  have hd := Nat.lt_of_lt_of_le (Nat.mul_pos hr (Nat.two_pow_pos _)) hrd
  have hpos : 0 < t := by rw [ht]; positivity
  have budget : 2 * (Fintype.card I * m) ≤ t := by rw [ht, hm]; exact le_of_eq (by ring)
  have survives := survival_from_compression ℂ univ.toList P Y (by simp) hL hr hrd ht
    hε he hT lower upper lip bad energy
  refine central_obstruction hpos budget A a lam cl weight z g parts hz kill ?_ hv height
  rw [← input]
  intro h
  apply survives
  apply detect
  funext x
  have heq := congrFun h x
  rw [scaled_run A a P view N scaled, Pi.zero_apply] at heq
  exact (mul_eq_zero.mp heq).resolve_left (pow_ne_zero _ (by exact_mod_cast hN.ne'))

#print axioms high_of_local_estimates
end ArithmeticBroadcast
