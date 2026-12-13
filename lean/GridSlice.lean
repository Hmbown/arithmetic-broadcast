import Compression
import Rank

/-! Split an array of tensor coordinates into surviving diagonal slots and
unrestricted error slots. On each diagonal slot each side of the cut may
initially have its own label, and the diagonal itself uses the same label
on the two sides. -/
namespace ArithmeticBroadcast
noncomputable section
open scoped Classical
variable {S : Type} [DecidableEq S] {n t d N m r : ℕ}

abbrev Dropped (ι : Fin n ↪ Fin t) := {k : Fin t // k ∉ Set.range ι}

def pack (B : Finset S) (ι : Fin n ↪ Fin t)
    (p : (Dropped ι → S → Fin d) × (Fin n → Fin d) × (Fin n → Fin d)) :
    Grid S (Fin d) t := fun s k =>
  if h : k ∈ Set.range ι then
    if s ∈ B then p.2.2 h.choose else p.2.1 h.choose
  else p.1 ⟨k, h⟩ s

@[simp] theorem pack_keep (B : Finset S) (ι : Fin n ↪ Fin t) (z : Dropped ι → S → Fin d)
    (i y : Fin n → Fin d) (s : S) (l : Fin n) :
    pack B ι (z, i, y) s (ι l) = if s ∈ B then y l else i l := by
  have h : ι l ∈ Set.range ι := ⟨l, rfl⟩
  simp [pack, h]

theorem pack_drop (B : Finset S) (ι : Fin n ↪ Fin t) (z : Dropped ι → S → Fin d)
    (i y : Fin n → Fin d) (s : S) (k : Fin t) (hk : k ∉ Set.range ι) :
    pack B ι (z, i, y) s k = z ⟨k, hk⟩ s := by
  simp [pack, hk]

theorem pack_injective {B : Finset S} (h : B.Nonempty) (hc : ∃ s, s ∉ B)
    (ι : Fin n ↪ Fin t) : Function.Injective (pack (d := d) B ι) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := hc
  rintro ⟨z, i, y⟩ ⟨z', i', y'⟩ hp
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext k s
    simpa only [pack_drop B ι _ _ _ _ _ k.property] using
      congrFun (congrFun hp s) k.val
  · funext l
    simpa [hb] using congrFun (congrFun hp b) (ι l)
  · funext l
    simpa [ha] using congrFun (congrFun hp a) (ι l)

theorem mem_range_pack (B : Finset S) (ι : Fin n ↪ Fin t) (x : Grid S (Fin d) t)
    (h : ∃ a : Fin n → Fin d, ∀ s l, x s (ι l) = a l) :
    x ∈ Set.range (pack B ι) := by
  obtain ⟨a, ha⟩ := h
  refine ⟨(fun k s => x s k.val, a, a), ?_⟩
  funext s k
  by_cases hk : k ∈ Set.range ι
  · obtain ⟨l, rfl⟩ := hk
    simp [ha]
  · exact pack_drop B ι _ _ _ s k hk

def cutColumn {B : Finset S} (e : Fin N ≃ (↥B → Fin d)) (v : Grid S (Fin d) t → ℂ)
    (x : Grid S (Fin d) t) (w : Fin t → Fin N) : ℂ :=
  v (fun s j => if hs : s ∈ B then e (w j) ⟨s, hs⟩ else x s j)

/-- Restricting the bad columns to diagonal slots keeps them in a common
compressed span, including arbitrary dependence on the other slots. -/
theorem pack_mem_slotSpan {B : Finset S} (e : Fin N ≃ (↥B → Fin d)) (ι : Fin n ↪ Fin t)
    (v : Grid S (Fin d) t → ℂ) (h : ∀ x, cutColumn e v x ∈ slotSpan ℂ t m N r)
    (z : Dropped ι → S → Fin d) (i : Fin n → Fin d) :
    (fun y => v (pack B ι (z, i, y))) ∈ slotSpan ℂ n (m - (t - n)) d r := by
  let σ := fun (y : Fin n → Fin d) (j : Fin t) =>
    e.symm (fun s : ↥B => pack B ι (z, i, y) s.val j)
  have keep (y : Fin n → Fin d) (l : Fin n) : σ y (ι l) = e.symm (fun _ => y l) := by
    apply congrArg e.symm
    funext s
    simp [s.property]
  have drop (y : Fin n → Fin d) (k : Fin t) (hk : k ∉ Set.range ι) : σ y k = σ i k := by
    apply congrArg e.symm
    funext s
    simp only [pack_drop B ι _ _ _ _ _ hk]
  let x := pack B ι (z, i, i)
  have eq : (fun y => v (pack B ι (z, i, y))) = fun y => cutColumn e v x (σ y) := by
    funext y
    apply congrArg v
    funext s k
    by_cases hs : s ∈ B
    · simp [hs, σ]
    · simp only [dite_eq_right hs]
      by_cases hk : k ∈ Set.range ι
      · obtain ⟨l, rfl⟩ := hk
        simp [x, hs]
      · simp only [x, pack_drop B ι _ _ _ _ _ hk]
  rw [eq]
  exact restrict_slotSpan ι (fun a => e.symm (fun _ => a)) (σ i) σ keep drop (h x)

#print axioms pack_injective
#print axioms mem_range_pack
#print axioms pack_mem_slotSpan
end
end ArithmeticBroadcast
