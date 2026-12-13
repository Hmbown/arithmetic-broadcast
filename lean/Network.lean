import Rank
import CutPrice
import Mathlib.Logic.Equiv.Prod

/-! A pairwise wire network has a column space spanned by one vector for
each assignment of its crossing wires. Parallel edges and loops are allowed. -/
namespace ArithmeticBroadcast
open Finset Submodule Module
noncomputable section
variable {S E : Type} [Fintype S] [Fintype E] [DecidableEq E] {d n : ℕ}

def wireOutput (k : E → ℕ) (f : S → Fin d → (∀ e, Fin (k e)) → ℂ)
    (z : S → Fin d) : ℂ :=
  ∑ x : (∀ e, Fin (k e)), ∏ s, f s (z s) x

variable [DecidableEq S] {A : Finset S}

/-- Fix the crossing wires and sum over the internal wires of the chosen side.
These partial contractions span all columns, regardless of the other side. -/
theorem wire_cut_rank (idx : Fin n ≃ (↥A → Fin d)) (u v : E → S)
    (k : E → ℕ) (hk : ∀ e, 0 < k e)
    (f : S → Fin d → (∀ e, Fin (k e)) → ℂ)
    (locality : ∀ s i x y, (∀ e, u e = s ∨ v e = s → x e = y e) → f s i x = f s i y) :
    cutRank idx (wireOutput k f) ≤ ∏ e, if separates A (u e) (v e) then k e else 1 := by
  let P (e : E) := u e ∈ A ∧ v e ∈ A
  let B (e : E) := separates A (u e) (v e) = true
  let X := ∀ e : {e // P e}, Fin (k e.val)
  let Y := ∀ e : {e // ¬P e}, Fin (k e.val)
  let C := ∀ e : {e // B e}, Fin (k e.val)
  let split := Equiv.piEquivPiSubtypeProd P (fun e => Fin (k e))
  have boundary (e : E) (he : B e) : ¬ P e := by
    rintro ⟨h₁, h₂⟩
    simp [B, separates, h₁, h₂] at he
  let restrict (y : Y) : C := fun e => y ⟨e.val, boundary e.val e.property⟩
  let fill (c : C) : Y := fun e => if he : B e.val then c ⟨e.val, he⟩ else ⟨0, hk e.val⟩
  let zeroInside : X := fun e => ⟨0, hk e.val⟩
  let L (c : C) (j : Fin n) : ℂ :=
    ∑ x : X, ∏ s : {s // s ∈ A}, f s.val (idx j s) (split.symm (x, fill c))
  let R (z : S → Fin d) (y : Y) : ℂ :=
    ∏ s : {s // s ∉ A}, f s.val (z s.val) (split.symm (zeroInside, y))
  have cols (z : S → Fin d) :
      column idx (wireOutput k f) z = ∑ y : Y, R z y • L (restrict y) := by
    funext j
    unfold column wireOutput
    rw [← Equiv.sum_comp split.symm, Fintype.sum_prod_type_right, Finset.sum_apply]
    refine sum_congr rfl fun y _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, L, Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun s => s ∈ A), mul_comm (R z y)]
    apply congrArg₂ (· * ·)
    · refine prod_congr (by ext a; simp) fun s _ => ?_
      rw [dite_eq_left s.property]
      apply locality
      intro e he
      simp only [split, Equiv.piEquivPiSubtypeProd_symm_apply]
      by_cases hp : P e
      · simp [hp]
      have hb : B e := by
        rcases he with he | he
        · have hu : u e ∈ A := he.symm ▸ s.property
          have hv : v e ∉ A := fun h => hp ⟨hu, h⟩
          simp [B, separates, hu, hv]
        · have hv : v e ∈ A := he.symm ▸ s.property
          have hu : u e ∉ A := fun h => hp ⟨h, hv⟩
          simp [B, separates, hu, hv]
      simp [hp, fill, hb, restrict]
    · unfold R
      refine prod_congr rfl fun s _ => ?_
      rw [dite_eq_right s.property]
      apply locality
      intro e he
      have hp : ¬P e := by
        rintro ⟨hu, hv⟩
        exact s.property (he.elim (fun h => h ▸ hu) (fun h => h ▸ hv))
      simp [split, hp]
  have span_le : span ℂ (Set.range (column idx (wireOutput k f))) ≤ span ℂ (Set.range L) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z, rfl⟩
    rw [cols]
    exact Submodule.sum_mem _ (fun y _ => Submodule.smul_mem _ _ (subset_span (Set.mem_range_self _)))
  refine (Submodule.finrank_mono span_le).trans ((finrank_range_le_card L).trans ?_)
  unfold C
  rw [Fintype.card_pi, ← prod_filter]
  simp only [Fintype.card_fin]
  rw [prod_subtype _ (p := B) (by intro e; simp [B])]

#print axioms wire_cut_rank
end
end ArithmeticBroadcast
