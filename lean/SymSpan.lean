import Color
import Dimension
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The span in Dimension is exactly the span of the fixed spaces of the
color-preserving slot subgroups. The polynomial coefficient argument uses
that the scalar field is infinite. No representation theory is needed. -/
namespace ArithmeticBroadcast
open Finset Submodule SlotCount Equiv
noncomputable section
variable {t m N r : ℕ}

/-- Pure generators whose selected factors come from a list of r vectors. -/
def coloredSpan (t m N r : ℕ) : Submodule ℂ ((Fin t → Fin N) → ℂ) :=
  span ℂ {v | ∃ (s : Finset (Fin t)), s.card = m ∧ ∃ (b : ↥s → Fin r)
    (M : Fin r → Fin N → ℂ) (x : Fin t → Fin N → ℂ), v = pureSlots x ∧
      ∀ i : ↥s, x i.val = M (b i)}

namespace SymSlot

private def expo (e : Exponents t N r) : (Fin N × Fin r) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (e i).val

private theorem expo_inj : Function.Injective (expo (t := t) (N := N) (r := r)) := by
  intro a b h
  funext i
  exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)

/-- Separate coefficient vectors by a linear form on the ambient space,
then extract each scalar coefficient by polynomial function extensionality. -/
private theorem coefficients {V : Type} [AddCommGroup V] [Module ℂ V]
    (U : Submodule ℂ V) (f : Exponents t N r → V)
    (h : ∀ M : Fin r → Fin N → ℂ, (∑ e, monomial M e • f e) ∈ U)
    (e : Exponents t N r) : f e ∈ U := by
  by_contra bad
  obtain ⟨l, hne, hker⟩ := Submodule.exists_le_ker_of_notMem bad
  have zero : (∑ u, MvPolynomial.monomial (expo u) (l (f u))) = 0 := by
    apply MvPolynomial.funext
    intro g
    rw [map_zero, map_sum]
    have hz := LinearMap.mem_ker.mp (hker (h fun j i => g (i, j)))
    rw [map_sum] at hz
    refine Eq.trans (sum_congr rfl fun u _ => ?_) hz
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), map_smul,
      smul_eq_mul, mul_comm]
    rfl
  apply hne
  have hc := congrArg (fun p : MvPolynomial (Fin N × Fin r) ℂ => p.coeff (expo e)) zero
  simpa only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_monomial,
    expo_inj.eq_iff, Fintype.sum_ite_eq'] using hc

private def fiber (s : Finset (Fin t)) (b : ↥s → Fin r) (z : ↥(sᶜ) → Fin N)
    (e : Exponents t N r) (y : Fin t → Fin N) : ℂ :=
  if tag s b y = (e, z) then 1 else 0

private theorem fiber_mem (s : Finset (Fin t)) (hs : s.card = m) (b : ↥s → Fin r)
    (z : ↥(sᶜ) → Fin N) (e : Exponents t N r) :
    fiber s b z e ∈ coloredSpan t m N r := by
  refine coefficients _ (fiber s b z) ?_ e
  intro M
  let x (i : Fin t) (j : Fin N) : ℂ :=
    if h : i ∈ s then M (b ⟨i,h⟩) j else
      if j = z ⟨i, mem_compl.mpr h⟩ then 1 else 0
  have inside (i : ↥s) : x i.val = M (b i) := by funext j; simp [x, i.property]
  refine subset_span ⟨s, hs, b, M, x, ?_, inside⟩
  funext y
  unfold pureSlots
  rw [← prod_mul_prod_compl s,
    prod_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl),
    prod_subtype (sᶜ) (p := fun i => i ∈ sᶜ) (fun _ => Iff.rfl)] <;> try infer_instance
  have outside (i : ↥(sᶜ)) : x i.val (y i.val) = if y i.val = z i then 1 else 0 := by
    simp [x, mem_compl.mp i.property]
  simp only [inside, outside, Fintype.prod_boole, prod_monomial, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, fiber, tag, Prod.mk.injEq]
  have key : (∀ i : ↥(sᶜ), y i.val = z i) ↔ (fun i : ↥(sᶜ) => y i.val) = z :=
    ⟨fun h => funext h, fun h => congrFun h⟩
  simp only [key]
  by_cases hy : (fun i : ↥(sᶜ) => y i.val) = z
  · simp only [hy, and_true, ↓reduceIte, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq]
  · simp only [hy, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]

end SymSlot
open SymSlot

theorem slotSpan_eq_colored (t m N r : ℕ) :
    slotSpan ℂ t m N r = coloredSpan t m N r := by
  apply le_antisymm
  · apply SlotCount.containment.trans
    apply span_le.mpr
    rintro _ ⟨⟨s,b,e,z⟩,rfl⟩
    exact fiber_mem s.val s.property b z e
  · apply span_le.mpr
    rintro _ ⟨s,hs,b,M,x,rfl,hx⟩
    refine subset_span ⟨x,s,span ℂ (Set.range M),rfl,hs.ge,?_,?_⟩
    · exact (finrank_range_le_card M).trans (Fintype.card_fin _).le
    · intro i
      rw [hx i]
      exact subset_span (Set.mem_range_self _)

/-- Equal tags yield an actual color-preserving permutation by matching
the fibers of each pair of color and coordinate value. -/
theorem sameTag_perm (s : Finset (Fin t)) (c : Fin t → Fin r) (y z : Fin t → Fin N)
    (h : tag s (fun i => c i.val) y = tag s (fun i => c i.val) z) :
    ∃ p, colorFix s c p ∧ z ∘ p = y := by
  let f (i : ↥s) := (y i.val, c i.val)
  let g (i : ↥s) := (z i.val, c i.val)
  have counts (u : Fin N × Fin r) :
      Fintype.card {i // f i = u} = Fintype.card {i // g i = u} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact congrArg Fin.val (congrFun (congrArg Prod.fst h) u)
  let e (u : Fin N × Fin r) : {i // f i = u} ≃ {i // g i = u} :=
    Fintype.equivOfCardEq (counts u)
  let q : Perm ↥s := Equiv.ofFiberEquiv e
  have he (i : ↥s) : g (q i) = f i := Equiv.ofFiberEquiv_map e i
  refine ⟨Perm.ofSubtype q, ⟨fun _ hi => Perm.ofSubtype_apply_of_not_mem q hi, ?_⟩, ?_⟩
  · intro i
    by_cases hi : i ∈ s
    · rw [Perm.ofSubtype_apply_of_mem q hi]
      exact congrArg Prod.snd (he ⟨i,hi⟩)
    · rw [Perm.ofSubtype_apply_of_not_mem q hi]
  · funext i
    rw [Function.comp_apply]
    by_cases hi : i ∈ s
    · rw [Perm.ofSubtype_apply_of_mem q hi]
      exact congrArg Prod.fst (he ⟨i,hi⟩)
    · rw [Perm.ofSubtype_apply_of_not_mem q hi]
      exact (congrFun (congrArg Prod.snd h) ⟨i,mem_compl.mpr hi⟩).symm

theorem fixed_mem_slotSpan (s : Finset (Fin t)) (hs : s.card = m) (c : Fin t → Fin r)
    (v : (Fin t → Fin N) → ℂ)
    (h : ∀ p, colorFix s c p → ∀ y, v (y ∘ p) = v y) :
    v ∈ slotSpan ℂ t m N r := by
  let b (i : ↥s) := c i.val
  have tag_eq (y z : Fin t → Fin N) (hyz : tag s b y = tag s b z) : v y = v z := by
    obtain ⟨p,hp,he⟩ := sameTag_perm s c y z hyz
    exact (congrArg v he.symm).trans (h p hp z)
  classical
  let coeff (u : Tag s N r) : ℂ :=
    if hu : ∃ y, tag s b y = u then v (Classical.choose hu) else 0
  have repr : v = ∑ u : Tag s N r, coeff u • fiber s b u.2 u.1 := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fiber, Prod.mk.eta,
      mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq]
    have hex : ∃ z, tag s b z = tag s b y := ⟨y,rfl⟩
    unfold coeff
    rw [dite_eq_left hex]
    exact tag_eq _ _ (Classical.choose_spec hex).symm
  rw [slotSpan_eq_colored, repr]
  apply Submodule.sum_mem
  intro u _
  exact Submodule.smul_mem _ _ (fiber_mem s hs b u.2 u.1)

theorem slotSpan_eq_fixed (t m N r : ℕ) (hr : 0 < r) :
    slotSpan ℂ t m N r = Submodule.span ℂ
      {v | ∃ s : Finset (Fin t), s.card = m ∧ ∃ c : Fin t → Fin r,
        ∀ p, colorFix s c p → ∀ y, v (y ∘ p) = v y} := by
  apply le_antisymm
  · rw [slotSpan_eq_colored]
    apply span_le.mpr
    rintro _ ⟨s,hs,b,M,x,rfl,hx⟩
    let c (i : Fin t) := if hi : i ∈ s then b ⟨i,hi⟩ else ⟨0,hr⟩
    have hcol (i : Fin t) (hi : i ∈ s) : x i = M (c i) := by
      simpa [c, hi] using hx ⟨i,hi⟩
    refine subset_span ⟨s, hs, c, ?_⟩
    intro p hp y
    unfold pureSlots
    refine prod_equiv p (by simp) ?_
    intro i _
    rw [Function.comp_apply]
    by_cases hi : i ∈ s
    · have hpi : p i ∈ s := by
        by_contra hn
        exact hn ((p.injective (hp.1 _ hn)).symm ▸ hi)
      rw [hcol i hi, hcol (p i) hpi, hp.2 i]
    · rw [hp.1 _ hi]
  · apply span_le.mpr
    rintro v ⟨s,hs,c,h⟩
    exact fixed_mem_slotSpan s hs c v h

#print axioms slotSpan_eq_fixed

#print axioms slotSpan_eq_colored
end
end ArithmeticBroadcast
