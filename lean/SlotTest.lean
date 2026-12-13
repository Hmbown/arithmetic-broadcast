import Divisibility
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-! A finite certificate for the high-precision case.
The local maps are the good projectors. Their construction, local estimates,
and integral expansion identities are inputs. No Schur-Weyl theorem is assumed
as a global axiom. -/

namespace ArithmeticBroadcast
open Finset

variable {I V : Type} [NormedAddCommGroup V]

def run (P : I → V → V) (cuts : List I) (v : V) := cuts.foldr P v

theorem loss (P : I → V → V)
    (lip : ∀ i x y, ‖P i x - P i y‖ ≤ ‖x - y‖)
    (cuts : List I) (v : V) :
    ‖v - run P cuts v‖ ≤ (cuts.map fun i => ‖v - P i v‖).sum := by
  induction cuts with
  | nil => simp [run]
  | cons i rest ih =>
    change ‖v - P i (run P rest v)‖ ≤ ‖v - P i v‖ + _
    rw [← sub_add_sub_cancel v (P i v) (P i (run P rest v))]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ((lip i _ _).trans ih))

theorem joint_nonzero (P : I → V → V)
    (lip : ∀ i x y, ‖P i x - P i y‖ ≤ ‖x - y‖)
    (cuts : List I) (v : V)
    (small : (cuts.map fun i => ‖v - P i v‖).sum < ‖v‖) :
    run P cuts v ≠ 0 := by
  intro h
  have bad := lt_of_le_of_lt (loss P lip cuts v) small
  rw [h, sub_zero] at bad
  exact lt_irrefl _ bad

omit [NormedAddCommGroup V] in
theorem run_commutes (P : I → V → V) (comm : ∀ i j, Function.Commute (P i) (P j))
    (cuts : List I) (i : I) (v : V) :
    P i (run P cuts v) = run P cuts (P i v) := by
  induction cuts with
  | nil => rfl
  | cons j rest ih =>
    change P i (P j (run P rest v)) = P j (run P rest (P i v))
    rw [comm i j _, ih]

theorem run_kills {U : Type} [Zero U] (P : I → U → U) (comm : ∀ i j, Function.Commute (P i) (P j))
    (zero : ∀ i, P i 0 = 0) (cuts : List I) (i : I)
    (hi : i ∈ cuts) (v : U) (kill : P i v = 0) :
    run P cuts v = 0 := by
  induction cuts with
  | nil => simp at hi
  | cons j rest ih =>
    change P j (run P rest v) = 0
    rcases List.mem_cons.mp hi with rfl | hj
    · rw [run_commutes P comm, kill]
      clear hi ih
      induction rest with
      | nil => rfl
      | cons l ls h => exact (congrArg (P l) h).trans (zero l)
    · rw [ih hj, zero]

variable [Fintype I] [DecidableEq I] {t : ℕ}

def count (w : Fin t → Option I) (i : Option I) :=
  (univ.filter fun j => w j = i).card

/-- The none slots are G, the others name one cut each. -/
theorem crowded (w : Fin t → Option I) (m : ℕ)
    (budget : 2 * (Fintype.card I * m) ≤ t)
    (few : 2 * count w none < t) : ∃ i, m ≤ count w (some i) := by
  have total : ∑ i, count w i = t := by
    unfold count
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  rw [Fintype.sum_option] at total
  by_contra! h
  have bound := Finset.sum_le_card_nsmul univ (fun i => count w (some i)) m
    (fun i _ => (h i).le)
  rw [card_univ, smul_eq_mul] at bound
  omega

/-- A coordinate chosen on the nonzero projected tensor gives the integer
expansion. Only the real part of the coordinate is needed for integer data.
The per-word inputs may come from complex tensor products. -/
theorem slot_obstruction {m b q L : ℕ} (ht : 0 < t)
    (budget : 2 * (Fintype.card I * m) ≤ t)
    (P : I → V → V) (comm : ∀ i j, Function.Commute (P i) (P j))
    (zero : ∀ i, P i 0 = 0) (lip : ∀ i x y, ‖P i x - P i y‖ ≤ ‖x - y‖)
    (v : V) (small : ((univ : Finset I).toList.map fun i => ‖v - P i v‖).sum < ‖v‖)
    (word : (Fin t → Option I) → V)
    (kill : ∀ w i, m ≤ count w (some i) → P i (word w) = 0)
    (witness : run P univ.toList v ≠ 0 →
      ∃ (c : ℕ → ℤ) (f : V → ℝ), f 0 = 0 ∧
        (∀ g, g ≤ t → (c g : ℝ) =
          ∑ w : Fin t → Option I with count w none = g, f (run P univ.toList (word w))) ∧
        groupedSum b q t c ≠ 0 ∧
        (groupedSum b q t c).natAbs ≤ 2 ^ ((b + L) * t)) :
    q ≤ b + 2 * L := by
  obtain ⟨c, f, hf, hc, hn, hs⟩ := witness (joint_nonzero P lip _ v small)
  refine half_obstruction ht ?_ hn hs
  intro g hg hlow
  apply (Int.cast_eq_zero (α := ℝ)).mp
  rw [hc g hg]
  apply Finset.sum_eq_zero
  intro w hw
  have he := (mem_filter.mp hw).2
  obtain ⟨i, hi⟩ := crowded w m budget (by rw [he]; exact hlow)
  rw [run_kills P comm zero _ i (by simp) _ (kill w i hi), hf]

#print axioms slot_obstruction
end ArithmeticBroadcast
