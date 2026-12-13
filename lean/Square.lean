import LP
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Real.Sqrt

/-! Unit-square corners in cyclic order, with the center as root. The
five-cycle and the singleton dual give matching exact certificates. -/
namespace ArithmeticBroadcast
open Finset
noncomputable section
local notation "S" => Option (Fin 4)
local notation "Edge" => WireEdge (Fin 4)

def squareLength (u v : S) : ℝ :=
  if u = v then 0 else if u = none ∨ v = none then Real.sqrt 2 / 2
  else if u.getD 0 + 2 = v.getD 0 then Real.sqrt 2 else 1

theorem square_pos (u v : S) (h : u ≠ v) : 0 < squareLength u v := by
  rw [squareLength, ite_eq_right h]
  split
  · positivity
  · split <;> positivity

theorem square_nonneg (u v : S) : 0 ≤ squareLength u v := by
  by_cases h : u = v
  · simp [squareLength, h]
  · exact (square_pos u v h).le

namespace Square
def radius : S → ℝ
  | none => (Real.sqrt 2 - 1) / 2
  | some _ => 1 / 2

def cut : S → Finset S
  | none => univ.erase none
  | some i => {some i}

theorem radius_nonneg (i : S) : 0 ≤ radius i := by
  have h : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  cases i <;> simp only [radius] <;> linarith

theorem radius_bound {u v : S} (h : u ≠ v) : radius u + radius v ≤ squareLength u v := by
  have hs : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  rw [squareLength, ite_eq_right h]
  cases u <;> cases v
  · contradiction
  · simp [radius]; linarith
  · simp [radius]; linarith
  · simp [radius]; split <;> linarith

private theorem cut_cross (u v i : S) :
    separates (cut i) u v = (decide (i = u) != decide (i = v)) := by
  cases i with
  | none => cases u <;> cases v <;> simp [cut, separates]
  | some i => simp [separates, cut, eq_comm]

theorem dual_load (u v : S) :
    (∑ i, if separates (cut i) u v then radius i else 0) ≤ squareLength u v := by
  by_cases h : u = v
  · simp [h, separates, squareLength]
  have term (i : S) : (if separates (cut i) u v then radius i else 0) =
      (if i = u then radius i else 0) + (if i = v then radius i else 0) := by
    rw [cut_cross]
    by_cases hu : i = u
    · subst i; simp [h]
    · by_cases hv : i = v
      · subst i; simp [hu]
      · simp [hu, hv]
  simp_rw [term]
  simpa [sum_add_distrib] using radius_bound h

theorem dual_total : ∑ i, radius i = (3 + Real.sqrt 2) / 2 := by
  rw [Fintype.sum_option]
  simp [radius]
  ring

theorem lower {x : Edge → ℝ} (hx : WireCover x) :
    (3 + Real.sqrt 2) / 2 ≤ ∑ e, x e * squareLength e.val.1 e.val.2 := by
  let crosses := fun (i : S) (e : Edge) => separates (cut i) e.val.1 e.val.2
  have h := weighted_cut_bound crosses radius x (fun e => squareLength e.val.1 e.val.2)
    hx.1 (fun e => dual_load _ _)
  rw [← dual_total]
  refine le_trans ?_ (h.trans_eq (sum_congr rfl fun _ _ => mul_comm _ _))
  apply sum_le_sum
  intro i _
  have ne : (cut i).Nonempty := by
    cases i with
    | none => exact ⟨some 0, by simp [cut]⟩
    | some i => simp [cut]
  exact le_mul_of_one_le_right (radius_nonneg i) (hx.2 _ ne (by cases i <;> simp [cut]))

private def a : Edge := ⟨(none, some 0), by decide⟩
private def b : Edge := ⟨(some 0, some 1), by decide⟩
private def c : Edge := ⟨(some 1, some 2), by decide⟩
private def d : Edge := ⟨(some 2, some 3), by decide⟩
private def e : Edge := ⟨(some 3, none), by decide⟩

def halfTour (x : Edge) : ℝ :=
  (if x = a then 1/2 else 0) + (if x = b then 1/2 else 0) +
  (if x = c then 1/2 else 0) + (if x = d then 1/2 else 0) + (if x = e then 1/2 else 0)

private theorem tour_sum (f : Edge → ℝ) :
    ∑ x, halfTour x * f x = (f a + f b + f c + f d + f e) / 2 := by
  simp [halfTour, add_mul, ite_mul, sum_add_distrib]
  ring

theorem tour_price :
    ∑ x, halfTour x * squareLength x.val.1 x.val.2 = (3 + Real.sqrt 2) / 2 := by
  rw [tour_sum (fun x => squareLength x.val.1 x.val.2)]
  norm_num [a,b,c,d,e,squareLength, show (0:Fin 4) + 2 ≠ 1 by decide,
    show (1:Fin 4) + 2 ≠ 2 by decide, show (2:Fin 4) + 2 ≠ 3 by decide]
  ring

theorem tour_cover : WireCover halfTour := by
  constructor
  · intro x
    unfold halfTour
    positivity
  intro A ne hn
  have h : some 0 ∈ A ∨ some 1 ∈ A ∨ some 2 ∈ A ∨ some 3 ∈ A := by
    obtain ⟨x,hx⟩ := ne
    cases x with
    | none => contradiction
    | some i => fin_cases i <;> simp_all
  have eq := tour_sum (fun edge => if separates A edge.val.1 edge.val.2 then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at eq
  rw [eq]
  by_cases h0 : some 0 ∈ A <;> by_cases h1 : some 1 ∈ A <;>
    by_cases h2 : some 2 ∈ A <;> by_cases h3 : some 3 ∈ A <;>
    first | (exfalso; simp [h0, h1, h2, h3] at h; done) | norm_num [a,b,c,d,e,separates,h0,h1,h2,h3,hn]

end Square

theorem square_price : IsWirePrice squareLength ((3 + Real.sqrt 2) / 2) :=
  ⟨Square.halfTour, Square.tour_cover, Square.tour_price, fun _ hx => Square.lower hx⟩

#print axioms square_nonneg
#print axioms square_pos
#print axioms square_price
end
end ArithmeticBroadcast
