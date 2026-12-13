import Laminar
import Expansion

/-! Turn integral central tests on laminar sets into an obstruction,
without supplying an integer witness, grouping identities or a height
bound on the value of a polynomial. -/
namespace ArithmeticBroadcast
open Finset Equiv
noncomputable section
variable {I S D : Type} [DecidableEq S] {t W : ℕ}
abbrev Grid (S D : Type) (t : ℕ) := S → Fin t → D

def test (A : I → Finset S) (a : I → Perm (Fin t) → ℤ) (i : I) :=
  slotMap (D := D) (A i) (fun p => (a i p : ℂ))

theorem run_monomials (A : I → Finset S) (a : I → Perm (Fin t) → ℤ)
    (weight : ∀ i, ∑ p, (a i p).natAbs ≤ W) (cuts : List I) :
    ∃ (M : Type) (_ : Fintype M) (c : M → ℤ) (idx : M → Grid S D t → Grid S D t),
      (∑ p, (c p).natAbs) ≤ W^cuts.length ∧
      ∀ (v : Grid S D t → ℂ) x, run (test A a) cuts v x =
        ∑ p, (c p : ℂ) * v (idx p x) := by
  induction cuts with
  | nil =>
    refine ⟨Unit, inferInstance, fun _ => 1, fun _ => id, ?_, ?_⟩ <;> simp [run]
  | cons i cuts ih =>
    obtain ⟨M, inst, c, idx, mass, repr⟩ := ih
    refine ⟨Perm (Fin t) × M, inferInstance, fun p => a i p.1 * c p.2,
      fun p x => idx p.2 (move (A i) p.1 x), ?_, ?_⟩
    · simp only [Fintype.sum_prod_type, Int.natAbs_mul, ← Finset.mul_sum, ← Finset.sum_mul,
        List.length_cons, pow_succ']
      exact Nat.mul_le_mul (weight i) mass
    · intro v x
      change slotMap (A i) (fun p => (a i p : ℂ)) (run (test A a) cuts v) x = _
      simp only [slotMap, repr, Fintype.sum_prod_type, Int.cast_mul, mul_assoc, Finset.mul_sum]

def slotWord (f : Fin t → (S → D) → ℂ) (x : Grid S D t) : ℂ :=
  ∏ j, f j (fun s => x s j)

variable [Fintype I] [DecidableEq I]

theorem central_obstruction {b q H R m : ℕ} (ht : 0 < t)
    (budget : 2 * (Fintype.card I * m) ≤ t)
    (A : I → Finset S) (a : I → Perm (Fin t) → ℤ)
    (lam : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i ∨ Disjoint (A i) (A j))
    (cl : ∀ i, central (a i)) (weight : ∀ i, ∑ p, (a i p).natAbs ≤ W)
    (z g : (S → D) → ℤ) (parts : I → (S → D) → ℂ)
    (hz : ∀ v, (z v : ℂ) = ∑ i, parts i v)
    (kill : ∀ w : Fin t → Option I, ∀ i, m ≤ count w (some i) →
      test A a i (slotWord (fun j => (w j).elim (fun v => (g v : ℂ)) parts)) = 0)
    (hne : run (test A a) univ.toList
      (slotWord (t := t) (fun _ v => ((z v + 2^(b+q)*g v : ℤ) : ℂ))) ≠ 0)
    (hv : ∀ v, (z v + 2^(b+q)*g v).natAbs ≤ R)
    (height : W^(Fintype.card I) * R^t ≤ 2^((b+H)*t)) : q ≤ b + 2*H := by
  obtain ⟨M, inst, c, idx, mass, repr⟩ := run_monomials (D := D) A a weight univ.toList
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
  let slots := fun (p : M) (j : Fin t) (s : S) => idx p x s j
  have repr' (f : Fin t → (S → D) → ℂ) :
      evaluateSlots c slots f = run (test A a) univ.toList (slotWord f) x := (repr (slotWord f) x).symm
  simp only [length_toList, card_univ] at mass
  refine integer_slot_bound ht c slots z g parts hz ?_ ?_ mass hv height
  · intro w few
    obtain ⟨i, hi⟩ := crowded w m budget few
    have cl' (l : I) : central (fun p => (a l p : ℂ)) :=
      fun p u => congrArg (fun n : ℤ => (n : ℂ)) (cl l p u)
    have comm (l k : I) : Function.Commute (test (D := D) A a l) (test A a k) :=
      slotMap_commute (cl' l) (cl' k) (lam l k)
    have zero (l : I) : test (D := D) A a l 0 = 0 := by funext v; simp [test, slotMap]
    rw [repr', run_kills _ comm zero _ i (by simp) _ (kill w i hi)]
    rfl
  · intro h
    apply hx
    rw [← repr']
    have h' := congrArg (fun n : ℤ => (n : ℂ)) h
    simpa only [evaluateSlots, Int.cast_sum, Int.cast_mul, Int.cast_prod, Int.cast_id,
      Int.cast_zero, Int.cast_add, Int.cast_pow, Int.cast_ofNat, Pi.zero_apply] using h'

#print axioms central_obstruction
end
end ArithmeticBroadcast
