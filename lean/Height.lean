import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! An integral height bound at the exact scalar threshold of the paper.
Squaring before rounding keeps the half logarithm of the alphabet size. -/
namespace ArithmeticBroadcast

/-- Exact integer form of ⌈1 + ½ log₂ d + 2 L log₂ t⌉ for positive d and t. -/
def paperHeight (d t L : ℕ) := Nat.clog 4 (4*d*t^(4*L))

theorem paperHeight_le_iff {d t L H : ℕ} :
    paperHeight d t L ≤ H ↔ 4*d*t^(4*L) ≤ 2^(2*H) := by
  rw [paperHeight, Nat.clog_le_iff_le_pow (by decide), pow_mul 2 2 H, show (2:ℕ)^2 = 4 by decide]

theorem paperHeight_bound (d t L : ℕ) :
    4*d*t^(4*L) ≤ 2^(2*paperHeight d t L) :=
  paperHeight_le_iff.mp le_rfl

/-- Linear growth of the integer height in any binary size bound for d. -/
theorem paperHeight_rate {d t L n : ℕ} (hn : 0 < n) (hd : d ≤ 2^n)
    (hL : 4*L ≤ d) (ht : t = 4*L*d^3) :
    paperHeight d t L ≤ (2+8*L)*n := by
  have ht' : t ≤ 2^(n*4) := by
    calc
      t ≤ d*d^3 := ht ▸ Nat.mul_le_mul_right _ hL
      _ = d^4 := by ring
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left hd _
  apply paperHeight_le_iff.mpr
  calc
    _ ≤ 4*2^n*(2^(n*4))^(4*L) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) (Nat.pow_le_pow_left ht' _)
    _ = 2^(2+n+n*4*(4*L)) := by rw [pow_add, pow_add, pow_mul 2 (n*4) (4*L)]; rfl
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      rw [show 2*((2+8*L)*n) = 4*n+n*4*(4*L) by ring]
      omega

theorem factorial_height {b d t L H R : ℕ} (hR : R^2 ≤ 2^(2*b+2) * d)
    (hh : 4*d*t^(4*L) ≤ 2^(2*H)) :
    (t.factorial^2)^L * R^t ≤ 2^((b+H)*t) := by
  have h : t^(2*L) * R ≤ 2^(b+H) := by
    apply (Nat.pow_le_pow_iff_left (n := 2) (by decide)).mp
    calc
      _ = t^(4*L) * R^2 := by rw [mul_pow, ← pow_mul, show 2*L*2 = 4*L by ring]
      _ ≤ t^(4*L) * (2^(2*b+2) * d) := Nat.mul_le_mul_left _ hR
      _ = 2^(2*b) * (4*d*t^(4*L)) := by rw [pow_add]; ring
      _ ≤ 2^(2*b) * 2^(2*H) := Nat.mul_le_mul_left _ hh
      _ = _ := by rw [← pow_add, ← pow_mul, show 2*b+2*H = (b+H)*2 by ring]
  calc
    _ ≤ ((t^t)^2)^L * R^t :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.factorial_le_pow t) _) _)
    _ = (t^(2*L) * R)^t := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm t (2*L)]
    _ ≤ (2^(b+H))^t := Nat.pow_le_pow_left h _
    _ = _ := by rw [pow_mul]

theorem scaled_height {X : Type*} [Fintype X] {b d t L H : ℕ} (v : X → ℤ)
    (h : ‖(WithLp.toLp 2 (fun x => (v x : ℂ)) : EuclideanSpace ℂ X)‖ ≤
      2^b * 2 * Real.sqrt d)
    (hh : 4*d*t^(4*L) ≤ 2^(2*H)) :
    ∃ R : ℕ, (∀ x, (v x).natAbs ≤ R) ∧ (t.factorial^2)^L * R^t ≤ 2^((b+H)*t) := by
  refine ⟨Nat.sqrt (2^(2*b+2)*d), ?_, factorial_height (Nat.sqrt_le' _) hh⟩
  intro x
  have he : ((v x).natAbs : ℝ) = |(v x : ℝ)| := by
    rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
  have hcoord : ‖(v x : ℂ)‖ ≤ 2^b * 2 * Real.sqrt d :=
    (PiLp.norm_apply_le (WithLp.toLp 2 (fun y => (v y : ℂ)) : EuclideanSpace ℂ X) x).trans h
  rw [Complex.norm_intCast, ← he] at hcoord
  have hs := pow_le_pow_left₀ (by positivity) hcoord 2
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, ← pow_mul, ← pow_add, Nat.mul_comm b 2] at hs
  apply Nat.le_sqrt'.mpr
  exact_mod_cast hs

#print axioms scaled_height
#print axioms paperHeight_bound
#print axioms paperHeight_rate
end ArithmeticBroadcast
