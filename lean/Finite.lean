import Large
import Small
import Loss

/-! Finite two-error lower bound on the sum of laminar cut ranks. -/
namespace ArithmeticBroadcast
open Finset
variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

theorem finite_rank_bound {d b q : ℕ} {ε : ℝ}
    (hL : 0 < Fintype.card I) (hq : 1 ≤ q)
    (hε : 0 ≤ ε) (he : ε * 2^(20*Fintype.card I) ≤ 1)
    (A : I → Finset (Option K))
    (lam : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i ∨ Disjoint (A i) (A j))
    (hb : ∀ i, (A i).Nonempty) (root : ∀ i, none ∉ A i)
    (z g : (Option K → Fin d) → ℤ) (parts : I → (Option K → Fin d) → ℂ)
    (hz : ∀ v, (z v : ℂ) = ∑ i, parts i v)
    (n : I → ℕ) (e : ∀ i, Fin (n i) ≃ (↥(A i) → Fin d))
    (E : (Option K → Fin d) → ℂ)
    (hE : ‖(WithLp.toLp 2 E : EuclideanSpace ℂ (Option K → Fin d))‖ ≤ (2^b * Real.sqrt d)*ε)
    (input : diagonal ((2:ℂ)^b) + E = fun x => ((z x + 2^(b+q)*g x : ℤ) : ℂ)) :
    d ≤ 2^(lossBits d (Fintype.card I) b q) * ∑ i, cutRank (e i) (parts i) := by
  have half : ε ≤ 1/2 := by
    have h : (2:ℝ)^1 ≤ 2^(20*Fintype.card I) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_one] at h
    linarith [mul_le_mul_of_nonneg_left h hε]
  have low := small_denominator hq hε half A hb root z g parts hz n e E hE input
  unfold lossBits
  split
  · rw [pow_add, pow_one, pow_mul, show (2:ℕ)^2 = 4 by decide]
    exact low
  next big =>
    by_contra! lt
    let r := ∑ i, cutRank (e i) (parts i)
    have hr : 0 < r := by
      by_contra! h
      change d ≤ 2*4^b*r at low
      rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at low
      omega
    have hrd : r * 2^(40*Fintype.card I) ≤ d := by rw [Nat.mul_comm]; exact lt.le
    exact big (large_modulus hL hr hrd rfl hε he A lam hb (fun i => ⟨none,root i⟩)
      z g parts hz n e (fun i => single_le_sum (f := fun j => cutRank (e j) (parts j))
        (fun _ _ => Nat.zero_le _) (mem_univ i)) E hE input)

#print axioms finite_rank_bound
end ArithmeticBroadcast
