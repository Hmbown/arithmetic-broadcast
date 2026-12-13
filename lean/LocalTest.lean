import Flat
import SelfAdjoint
import Energy

/-! The local permutation test is the only representation-theoretic input.
Everything else below is derived on the actual complex grid. -/
namespace ArithmeticBroadcast
open Finset Equiv
noncomputable section
variable {S : Type} [DecidableEq S] {d t N m r : ℕ}

structure SlotProjector (m N r : ℕ) (a : Perm (Fin t) → ℤ) : Prop where
  cl : central a
  coef : ∀ p, (a p).natAbs ≤ t.factorial
  kill : killsSpan a m N r
  residual : ∀ v : (Fin t → Fin N) → ℂ,
    (fun y => v y - (t.factorial : ℂ)⁻¹ *
      ∑ p : Perm (Fin t), (a p : ℂ) * v (fun j => y (p j))) ∈ slotSpan ℂ t m N r

variable {B : Finset S} {a : Perm (Fin t) → ℤ}

/-- Permuting the left slots leaves the right column index fixed. -/
theorem cut_residual (e : Fin N ≃ (↥B → Fin d)) (ha : SlotProjector m N r a)
    (v : EuclideanSpace ℂ (Grid S (Fin d) t)) (x : Grid S (Fin d) t) :
    cutColumn e (v - normalizedTest B a v).ofLp x ∈ slotSpan ℂ t m N r := by
  convert ha.residual (cutColumn e v.ofLp x) using 1
  funext y
  simp only [cutColumn, WithLp.ofLp_sub, Pi.sub_apply, normalizedTest_apply, slotMap]
  congr 2
  refine sum_congr rfl fun p _ => ?_
  apply congrArg ((a p : ℂ) * ·)
  apply congrArg v.ofLp
  funext s j
  by_cases hs : s ∈ B <;> simp [move, hs]

theorem cut_kill (e : Fin N ≃ (↥B → Fin d)) (ha : SlotProjector m N r a)
    (v : EuclideanSpace ℂ (Grid S (Fin d) t))
    (h : ∀ x, cutColumn e v.ofLp x ∈ slotSpan ℂ t m N r) :
    normalizedTest B a v = 0 := by
  apply WithLp.ofLp_injective 2
  funext x
  rw [normalizedTest_apply, WithLp.ofLp_zero, Pi.zero_apply]
  apply mul_eq_zero_of_right
  let y := fun j => e.symm (fun s : ↥B => x s.val j)
  refine Eq.trans ?_ (ha.kill _ (h x) y)
  unfold slotMap
  refine sum_congr rfl fun p _ => ?_
  apply congrArg ((a p : ℂ) * ·)
  unfold cutColumn
  apply congrArg v.ofLp
  funext s j
  by_cases hs : s ∈ B <;> simp [move, hs, y]

variable [Fintype S]

theorem cut_pyth (e : Fin N ≃ (↥B → Fin d)) (ha : SlotProjector m N r a)
    (v : EuclideanSpace ℂ (Grid S (Fin d) t)) :
    ‖v‖^2 = ‖v - normalizedTest B a v‖^2 + ‖normalizedTest B a v‖^2 :=
  normalizedTest_energy B a (central_inv ha.cl) v (cut_kill e ha _ (cut_residual e ha v))

theorem cut_energy (e : Fin N ≃ (↥B → Fin d)) (ha : SlotProjector m N r a)
    (hb : B.Nonempty) (hc : ∃ s, s ∉ B) (hd : 0 < d)
    (u : ℂ) (E : (S → Fin d) → ℂ) (w : Fin t → Bool) :
    let Y := signedWord (diagonal u) E w
    ‖Y - normalizedTest B a Y‖^2 ≤ ‖Y‖^2 *
      ((Module.finrank ℂ (slotSpan ℂ (t-errors w) (m-errors w) d r) : ℝ) /
        (d : ℝ)^(t-errors w)) := by
  classical
  let Y := signedWord (diagonal u) E w
  obtain ⟨ι,c,supp,diag⟩ := flat_word hb hc u E w
  have hn : errors w ≤ t := by
    unfold errors
    exact (card_filter_le ..).trans (by simp)
  have hh : t - (t - errors w) = errors w := by omega
  have bound := slice_energy (slotSpan ℂ (t-errors w) (m-errors w) d r)
    (pack B ι) (pack_injective hb hc ι) (by simp; positivity)
    Y (normalizedTest B a Y) c supp diag
    (fun z i => by
      simpa only [hh] using
        pack_mem_slotSpan e ι _ (cut_residual e ha Y) z i) (cut_pyth e ha Y)
  simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using bound

#print axioms cut_energy
end
end ArithmeticBroadcast
