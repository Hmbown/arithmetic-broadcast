import Finite
import Network
import GroupRanks
import Charge

/-! Finite lower bound in the wire model. Common edge lists permit
arbitrary networks by assigning dimension one to missing wires. -/
namespace ArithmeticBroadcast
open Finset
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {d b q : ℕ} {ε : ℝ}

/-- The scaled network output is z and G = 2^q g. The sign convention
is E = 2^b (Z + G - diagonal). No bound is imposed on g. -/
structure Scheme (K : Type) [Fintype K] [DecidableEq K] (d b q : ℕ) (ε : ℝ) where
  count : ℕ
  wires : ℕ
  u : Fin wires → Option K
  v : Fin wires → Option K
  k : Fin count → Fin wires → ℕ
  hk : ∀ j l, 0 < k j l
  f : ∀ j, Option K → Fin d → (∀ l, Fin (k j l)) → ℂ
  localFactors : ∀ j s i x y, (∀ l, u l = s ∨ v l = s → x l = y l) →
    f j s i x = f j s i y
  z : (Option K → Fin d) → ℤ
  g : (Option K → Fin d) → ℤ
  E : (Option K → Fin d) → ℂ
  integral : ∀ x, (z x : ℂ) = 2^b * ∑ j, wireOutput (k j) (f j) x
  small : ‖(WithLp.toLp 2 E : EuclideanSpace ℂ (Option K → Fin d))‖ ≤ (2^b * Real.sqrt d)*ε
  input : diagonal ((2:ℂ)^b) + E = fun x => ((z x + 2^(b+q)*g x : ℤ) : ℂ)

namespace Scheme

/-- Natural log units. Dividing by log 2 converts to bits. -/
def cost (M : Scheme K d b q ε) (ℓ : Option K → Option K → ℝ) (j : Fin M.count) :=
  ∑ l, ℓ (M.u l) (M.v l) * Real.log (M.k j l)

def price (M : Scheme K d b q ε) (ℓ : Option K → Option K → ℝ) (C : ℝ) :=
  ∑ j, Real.exp (M.cost ℓ j / C)

theorem laminar_bound {I : Type} [Fintype I] [DecidableEq I]
    (M : Scheme K d b q ε) (ℓ : Option K → Option K → ℝ)
    (A : I → Finset (Option K)) (w : I → ℝ)
    (lam : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i ∨ Disjoint (A i) (A j))
    (hb : ∀ i, (A i).Nonempty) (root : ∀ i, none ∉ A i)
    (hw : ∀ i, 0 ≤ w i) (hp : 0 < ∑ i, w i)
    (feasible : ∀ u v, (∑ i, if separates (A i) u v then w i else 0) ≤ ℓ u v)
    (hq : 1 ≤ q) (hε : 0 ≤ ε) (he : ε * 2^(20*Fintype.card I) ≤ 1) :
    (d : ℝ) ≤ 2^(lossBits d (Fintype.card I) b q) * M.price ℓ (∑ i, w i) := by
  let crosses (i : I) (l : Fin M.wires) := separates (A i) (M.u l) (M.v l)
  obtain ⟨c,hc⟩ := charge_family crosses w M.k (fun l => ℓ (M.u l) (M.v l)) hw hp M.hk
    (fun l => feasible _ _)
  let n := fun i => Fintype.card (↥(A i) → Fin d)
  let e := fun i => (Fintype.equivFin (↥(A i) → Fin d)).symm
  let T := fun j => ((2:ℂ)^b) • wireOutput (M.k j) (M.f j)
  obtain ⟨parts, hz, rank⟩ := group_ranks A n e T c
  have hsum (x) : (M.z x : ℂ) = ∑ i, parts i x := by
    rw [M.integral, mul_sum, ← hz]
    rfl
  have hL : 0 < Fintype.card I := by
    obtain ⟨i, _, _⟩ := (sum_pos_iff_of_nonneg (fun i _ => hw i)).mp hp
    exact Fintype.card_pos_iff.mpr ⟨i⟩
  have hr := finite_rank_bound hL hq hε he A lam hb root M.z M.g parts hsum n e M.E M.small M.input
  have budget : (∑ i, cutRank (e i) (parts i)) ≤
      ∑ j, ∏ l, if crosses (c j) l then M.k j l else 1 := by
    refine rank.trans (sum_le_sum fun j _ => ?_)
    exact (cutRank_smul_le (e (c j)) _ _).trans
      (wire_cut_rank _ M.u M.v _ (M.hk j) _ (M.localFactors j))
  have h := Nat.cast_le (α := ℝ) |>.mpr (hr.trans (Nat.mul_le_mul_left _ budget))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_left hc (by positivity))

#print axioms laminar_bound
end Scheme
end
end ArithmeticBroadcast
