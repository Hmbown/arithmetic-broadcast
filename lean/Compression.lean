import Dimension

/-! Restrict the common-subspace test to the surviving diagonal coordinates.
A fixed choice of the discarded coordinates contributes only a scalar
on each generator. Neither the slot span nor the compression depends on
a particular choice of the small subspace. -/
namespace ArithmeticBroadcast
open Finset
variable {K : Type*} [Field K] {n t m d N r : ℕ}

/-- On surviving slots read a common map u. Freeze all other slots at z.
The generators of the bad space then restrict to scalar multiples of
generators of the smaller bad space. -/
theorem restrict_slotSpan (ι : Fin n ↪ Fin t) (u : Fin d → Fin N)
    (z : Fin t → Fin N) (σ : (Fin n → Fin d) → Fin t → Fin N)
    (keep : ∀ y i, σ y (ι i) = u (y i))
    (drop : ∀ y k, k ∉ Set.range ι → σ y k = z k)
    {f : (Fin t → Fin N) → K} (hf : f ∈ slotSpan K t m N r) :
    (fun y => f (σ y)) ∈ slotSpan K n (m - (t - n)) d r := by
  let R : (Fin N → K) →ₗ[K] (Fin d → K) :=
    { toFun := fun v i => v (u i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let res : ((Fin t → Fin N) → K) →ₗ[K] ((Fin n → Fin d) → K) :=
    { toFun := fun v y => v (σ y)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  suffices slotSpan K t m N r ≤ (slotSpan K n (m - (t - n)) d r).comap res from this hf
  apply Submodule.span_le.mpr
  rintro _ ⟨x, s, U, rfl, hs, hr, hx⟩
  have eq : res (pureSlots x) =
      (∏ k ∈ (univ.map ι)ᶜ, x k (z k)) • pureSlots (fun i => R (x (ι i))) := by
    funext y
    change (∏ k, x k (σ y k)) = (∏ k ∈ (univ.map ι)ᶜ, x k (z k)) *
      ∏ i, x (ι i) (u (y i))
    rw [← prod_mul_prod_compl (univ.map ι), prod_map, mul_comm]
    congr 1
    · refine prod_congr rfl fun k hk => ?_
      rw [drop y k (by simpa [Set.mem_range] using hk)]
    · exact prod_congr rfl fun i _ => congrArg (x (ι i)) (keep y i)
  change res (pureSlots x) ∈ slotSpan K n (m - (t - n)) d r
  rw [eq]
  exact Submodule.smul_mem _ _ (compressed_mem_slotSpan x ι R U hr s hs
    (fun i hi => hx ⟨i, hi⟩))

/-- Error-slot contractions may combine different frozen coordinates,
source columns, and embeddings. Only the slot counts and dimensions agree. -/
theorem sum_restrict_slotSpan {J : Type*} [Fintype J] (a : J → K)
    (ι : J → Fin n ↪ Fin t) (u : J → Fin d → Fin N)
    (z : J → Fin t → Fin N) (σ : J → (Fin n → Fin d) → Fin t → Fin N)
    (keep : ∀ j y i, σ j y (ι j i) = u j (y i))
    (drop : ∀ j y k, k ∉ Set.range (ι j) → σ j y k = z j k)
    (f : J → (Fin t → Fin N) → K) (hf : ∀ j, f j ∈ slotSpan K t m N r) :
    (fun y => ∑ j, a j * f j (σ j y)) ∈ slotSpan K n (m - (t - n)) d r := by
  have eq : (fun y => ∑ j, a j * f j (σ j y)) =
      ∑ j, a j • (fun y => f j (σ j y)) := by
    funext y
    simp only [sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [eq]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _
    (restrict_slotSpan (ι j) (u j) (z j) (σ j) (keep j) (drop j) (hf j)))

#print axioms restrict_slotSpan
#print axioms sum_restrict_slotSpan
end ArithmeticBroadcast
