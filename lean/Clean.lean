import Thinning

/-! An independent class of labels leaves no inconsistent entries of
the signed norm error on the entire restricted grid. -/
namespace ArithmeticBroadcast
open Finset
variable {K : Type} [Fintype K] [DecidableEq K] {d b : ℕ}

def restrictRow (s : Finset (Fin d)) (i : ↥s) (u : K → ↥s) (o : Option K) : Fin d :=
  Option.elim o i.val fun k => (u k).val

theorem clean_rows (B : (Option K → Fin d) → ℤ)
    (few : 4 * (univ.filter fun x => x ≠ (fun _ => x none) ∧ B x ≠ 0).card ≤ 4^b*d)
    (small : 4 * (univ.filter fun i : Fin d =>
      ¬ (0 < B (fun _ => i) ∧ B (fun _ => i) < 2^(b+1))).card ≤ d) :
    ∃ s : Finset (Fin d), d ≤ 2*4^b*s.card ∧
      (∀ i : ↥s, 0 < B (restrictRow s i (fun _ => i)) ∧
        B (restrictRow s i (fun _ => i)) < 2^(b+1)) ∧
      ∀ i : ↥s, ∀ u : K → ↥s, u ≠ (fun _ => i) → B (restrictRow s i u) = 0 := by
  let edges := univ.filter fun x : Option K → Fin d => x ≠ (fun _ => x none) ∧ B x ≠ 0
  let bad := univ.filter fun i : Fin d => ¬ (0 < B (fun _ => i) ∧ B (fun _ => i) < 2^(b+1))
  have pick (x : Option K → Fin d) : ∃ k, x ∈ edges → x none ≠ x k := by
    by_cases h : x ∈ edges
    · obtain ⟨k,hk⟩ := Function.ne_iff.mp (mem_filter.mp h).2.1
      exact ⟨k, fun _ => Ne.symm hk⟩
    · exact ⟨none, fun hx => (h hx).elim⟩
  choose k hk using pick
  obtain ⟨s,hs,good,conflict⟩ := thin_labels (by positivity : 0 < 4^b) edges
    (fun x => x none) (fun x => x (k x)) hk bad few small
  refine ⟨s,hs,?_,?_⟩
  · intro i
    have hi := good i.val i.property
    have eq : restrictRow (K := K) s i (fun _ => i) = fun _ => i.val := by
      funext o
      cases o <;> rfl
    rw [eq]
    exact of_not_not fun hh => hi (mem_filter.mpr ⟨mem_univ _,hh⟩)
  · intro i u hu
    let x := restrictRow s i u
    by_contra hn
    have hx : x ∈ edges := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, hn⟩
      intro h
      exact hu (funext fun j => Subtype.ext (congrFun h (some j)))
    apply conflict x hx i.property
    cases k x with
    | none => exact i.property
    | some j => exact (u j).property

#print axioms clean_rows
end ArithmeticBroadcast
