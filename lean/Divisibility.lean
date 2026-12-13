import Std

/-!
# Arithmetic obstruction for a homogeneous integer witness

Evaluate a degree-`t` integral witness on `2^b B`, where `B = Z + G`,
`2^b Z` is integral and `G` is divisible by `2^q`. Group expansion terms
by their number `g` of divisible factors. After extracting `(2^(b+q))^g`,
the remaining signed integer coefficient is `c g`.

The inputs here are the resulting integer expansion, cancellation of the
low groups, nonvanishing, and a size bound. Constructing such a witness
from a tensor decomposition is a separate step.
-/

namespace ArithmeticBroadcast

/-- Grouped expansion over the possible counts of divisible factors. -/
def groupedSum (b q t : Nat) (c : Nat → Int) : Int :=
  ((List.range (t + 1)).map fun g => ((2 : Int) ^ (b + q)) ^ g * c g).sum

/-- Terms of degree below the cutoff may cancel within each group. -/
theorem groupedSum_dvd {b q t cutoff : Nat} {c : Nat → Int}
    (hzero : ∀ g, g ≤ t → g < cutoff → c g = 0) :
    (2 : Int) ^ ((b + q) * cutoff) ∣ groupedSum b q t c := by
  have aux (xs : List Nat) (hx : ∀ g ∈ xs, g ≤ t) :
      (2 : Int) ^ ((b + q) * cutoff) ∣
        (xs.map fun g => ((2 : Int) ^ (b + q)) ^ g * c g).sum := by
    induction xs with
    | nil => exact Int.dvd_zero _
    | cons g gs ih =>
      rw [List.map_cons, List.sum_cons]
      refine Int.dvd_add ?_ (ih fun j hj => hx j (List.mem_cons_of_mem _ hj))
      by_cases h : g < cutoff
      · rw [hzero g (hx g (List.mem_cons_self ..)) h, Int.mul_zero]
        exact Int.dvd_zero _
      · apply Int.dvd_mul_of_dvd_left
        rw [Int.pow_mul, ← Nat.add_sub_of_le (Nat.le_of_not_gt h),
          Int.pow_add _ cutoff (g - cutoff)]
        exact ⟨_, rfl⟩
  exact aux (List.range (t + 1)) (fun _ hg => Nat.le_of_lt_succ (List.mem_range.mp hg))

/-- Retain the precise exponent inequality for arbitrary cutoffs and heights. -/
theorem groupedSum_height {b q t cutoff height : Nat} {c : Nat → Int}
    (hzero : ∀ g, g ≤ t → g < cutoff → c g = 0)
    (hne : groupedSum b q t c ≠ 0)
    (hsize : (groupedSum b q t c).natAbs ≤ 2 ^ height) :
    (b + q) * cutoff ≤ height := by
  have hdiv := Int.natAbs_dvd_natAbs.mpr (groupedSum_dvd (b := b) (q := q) hzero)
  rw [Int.natAbs_pow] at hdiv
  exact (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
    (Nat.le_trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdiv) hsize)

/-- A nonzero witness of size at most `2^((b+L)t)` whose surviving terms
use at least half divisible factors forces `q ≤ b + 2L`, even for odd t. -/
theorem half_obstruction {b q t L : Nat} {c : Nat → Int}
    (ht : 0 < t)
    (hzero : ∀ g, g ≤ t → 2 * g < t → c g = 0)
    (hne : groupedSum b q t c ≠ 0)
    (hsize : (groupedSum b q t c).natAbs ≤ 2 ^ ((b + L) * t)) :
    q ≤ b + 2 * L := by
  have h := groupedSum_height (cutoff := (t + 1) / 2)
    (fun g hg hlow => hzero g hg (by omega)) hne hsize
  have h' : (b + q) * t ≤ ((b + L) + (b + L)) * t := by
    calc
      _ ≤ (b + q) * ((t + 1) / 2 + (t + 1) / 2) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by
        rw [Nat.mul_add, Nat.add_mul (b + L) (b + L) t]
        exact Nat.add_le_add h h
  have := Nat.le_of_mul_le_mul_right h' ht
  omega

#print axioms half_obstruction

end ArithmeticBroadcast
