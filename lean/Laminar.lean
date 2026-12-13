import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

/-! Nested or disjoint cut tests commute on actual tensor coordinates. -/
namespace ArithmeticBroadcast
open Equiv

variable {S D J K : Type} [DecidableEq S] [Fintype J] [DecidableEq J] [CommRing K]

/-- The pullback of a slot permutation on all sites in A. -/
def move (A : Finset S) (p : Perm J) (x : S → J → D) : S → J → D :=
  fun s j => if s ∈ A then x s (p j) else x s j

def central (a : Perm J → K) : Prop := ∀ p q : Perm J, a (q.permCongr p) = a p

def slotMap (A : Finset S) (a : Perm J → K)
    (v : (S → J → D) → K) (x : S → J → D) :=
  ∑ p : Perm J, a p * v (move A p x)

omit [Fintype J] [DecidableEq J] in
/-- Acting on a larger set conjugates the smaller permutation. -/
theorem move_nested {A B : Finset S} (h : A ⊆ B) (p q : Perm J) (x : S → J → D) :
    move B q (move A p x) = move A (q.symm.permCongr p) (move B q x) := by
  funext s j
  by_cases hs : s ∈ A
  · simp [move, hs, h hs]
  · simp [move, hs]

omit [Fintype J] [DecidableEq J] in
theorem move_disjoint {A B : Finset S} (h : Disjoint A B)
    (p q : Perm J) (x : S → J → D) :
    move B q (move A p x) = move A p (move B q x) := by
  funext s j
  by_cases hs : s ∈ A
  · simp [move, hs, Finset.disjoint_left.mp h hs]
  · simp [move, hs]

theorem slotMap_left {A B : Finset S} {a b : Perm J → K} (ha : central a)
    (h : A ⊆ B ∨ Disjoint A B) :
    Function.Commute (slotMap (D := D) A a) (slotMap B b) := by
  intro v
  funext x
  simp only [slotMap, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases h with hab | hab
  · rw [← Equiv.sum_comp (q.symm.permCongr)
      (fun p => b q * (a p * v (move A p (move B q x))))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ha p q.symm, move_nested hab, mul_left_comm]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [move_disjoint hab, mul_left_comm]

theorem slotMap_commute {A B : Finset S} {a b : Perm J → K}
    (ha : central a) (hb : central b)
    (h : A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) :
    Function.Commute (slotMap (D := D) A a) (slotMap B b) := by
  rcases h with h | h | h
  · exact slotMap_left ha (.inl h)
  · exact (slotMap_left hb (.inl h)).symm
  · exact slotMap_left ha (.inr h)

#print axioms slotMap_commute
end ArithmeticBroadcast
