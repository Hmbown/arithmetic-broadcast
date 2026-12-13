import GridSlice
import Words

/-! A signed expansion word is supported on the packed grid. On each slice
of fixed error coordinates it is a scalar times the identity across the cut. -/
namespace ArithmeticBroadcast
open Finset
noncomputable section

private theorem diagonal_slots {t : ℕ} (w : Fin t → Bool) :
    ∃ ι : Fin (t - errors w) ↪ Fin t, ∀ k, k ∈ Set.range ι ↔ w k = false := by
  let g := (univ.filter fun k => w k)ᶜ
  have hg : Fintype.card ↥g = t - errors w := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
    rfl
  let e := (Fintype.equivFinOfCardEq hg).symm
  let ι : Fin (t - errors w) ↪ Fin t := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨ι, fun k => ?_⟩
  have he : k ∈ Set.range ι ↔ k ∈ g := by
    constructor
    · rintro ⟨l, rfl⟩
      exact (e l).property
    · intro hk
      obtain ⟨l, hl⟩ := e.surjective ⟨k, hk⟩
      exact ⟨l, congrArg Subtype.val hl⟩
  simp [he, g]

variable {S : Type} [Fintype S] [DecidableEq S] {d t : ℕ}

omit [DecidableEq S] in
private theorem zero_at_mismatch (a : ℂ) (E : (S → Fin d) → ℂ) (w : Fin t → Bool)
    (x : Grid S (Fin d) t) (l : Fin t) (hl : w l = false) (s s' : S)
    (hx : x s l ≠ x s' l) : signedWord (diagonal a) E w x = 0 := by
  have h : ¬ ∀ i j, x i l = x j l := fun h => hx (h s s')
  change (∏ k, (if w k then E else diagonal a) (fun i => x i k)) = 0
  apply prod_eq_zero (mem_univ l)
  simp [hl, diagonal, h]

/-- The embedding indexes exactly the slots that carry diagonal factors.
The surviving diagonal entries have the same amplitude on both sides,
depending only on the unrestricted coordinates. -/
theorem flat_word {B : Finset S} (h : B.Nonempty) (hc : ∃ s, s ∉ B)
    (a : ℂ) (E : (S → Fin d) → ℂ) (w : Fin t → Bool) :
    ∃ (ι : Fin (t-errors w) ↪ Fin t) (c : (Dropped ι → S → Fin d) → ℂ),
      (∀ x ∉ Set.range (pack (d := d) B ι), signedWord (diagonal a) E w x = 0) ∧
      (∀ z i j, signedWord (diagonal a) E w (pack B ι (z,i,j)) = if j = i then c z else 0) := by
  classical
  obtain ⟨ι, hι⟩ := diagonal_slots w
  obtain ⟨s, hs⟩ := h
  obtain ⟨s', hs'⟩ := hc
  have hw (l : Fin (t-errors w)) : w (ι l) = false := (hι _).mp ⟨l, rfl⟩
  let c := fun z : Dropped ι → S → Fin d =>
    ∏ k, if hk : k ∈ Set.range ι then a else E (z ⟨k, hk⟩)
  refine ⟨ι, c, ?_, ?_⟩
  · intro x hx
    by_contra hne
    apply hx
    apply mem_range_pack
    refine ⟨fun l => x s (ι l), fun b l => ?_⟩
    by_contra hm
    exact hne (zero_at_mismatch a E w x _ (hw l) b s hm)
  · intro z i j
    split
    next he =>
      subst j
      change (∏ k, (if w k then E else diagonal a)
        (fun b => pack B ι (z, i, i) b k)) = c z
      apply prod_congr rfl
      intro k _
      by_cases hk : k ∈ Set.range ι
      · obtain ⟨l, rfl⟩ := hk
        simp [hw, diagonal]
      · have htrue : w k = true := Bool.eq_true_of_not_eq_false (fun h => hk ((hι k).mpr h))
        simp [hk, htrue, pack_drop B ι _ _ _ _ _ hk]
    next he =>
      obtain ⟨l, hl⟩ := Function.ne_iff.mp he
      apply zero_at_mismatch a E w _ _ (hw l) s s'
      simp [hs, hs', hl]

#print axioms flat_word
end
end ArithmeticBroadcast
