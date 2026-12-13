import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Dimension of the span of pure tensors whose selected factors lie in a
common small subspace. Grouping coordinate products by exponent tables gives
a single generating family independent of that subspace, over any field. -/

namespace ArithmeticBroadcast
open Finset Module Submodule
noncomputable section
variable {K : Type*} [Field K] {d r n a : ℕ}

/-- The coordinate model of a pure tensor on n slots. -/
def pureSlots (x : Fin n → Fin d → K) : (Fin n → Fin d) → K :=
  fun y => ∏ i, x i (y i)

/-- The small space and the selected slots may vary from tensor to tensor. -/
def slotSpan (K : Type*) [Field K] (n a d r : ℕ) :
    Submodule K ((Fin n → Fin d) → K) :=
  span K {v | ∃ (x : Fin n → Fin d → K) (s : Finset (Fin n)) (U : Submodule K (Fin d → K)),
    v = pureSlots x ∧ a ≤ s.card ∧ finrank K U ≤ r ∧ ∀ i : ↥s, x i.val ∈ U}

/-- Applying a common compression to n of the t factors loses at most t-n
selected positions. Factors on discarded slots are unrestricted. -/
theorem compressed_mem_slotSpan {E : Type*} [AddCommGroup E] [Module K E] {t m : ℕ}
    (x : Fin t → E) (ι : Fin n ↪ Fin t) (R : E →ₗ[K] (Fin d → K))
    (U : Submodule K E) [Module.Finite K U] (hr : finrank K U ≤ r)
    (s : Finset (Fin t)) (hs : m ≤ s.card) (hx : ∀ i ∈ s, x i ∈ U) :
    pureSlots (fun i => R (x (ι i))) ∈ slotSpan K n (m - (t - n)) d r := by
  let p := univ.filter (fun i => ι i ∈ s)
  have hsub : (pᶜ.map ι) ⊆ sᶜ := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
    simpa [p] using hi
  have hcard : m - (t - n) ≤ p.card := by
    have hc := card_le_card hsub
    have hst := s.card_le_univ
    simp only [card_map, card_compl, Fintype.card_fin] at hc hst
    omega
  refine subset_span ⟨_, p, U.map R, rfl, hcard, (finrank_map_le R U).trans hr, ?_⟩
  intro i
  exact ⟨x (ι i.val), hx _ (mem_filter.mp i.property).2, rfl⟩

namespace SlotCount

abbrev Exponents (n d r : ℕ) := (Fin d × Fin r) → Fin (n+1)

def powers (s : Finset (Fin n)) (b : ↥s → Fin r) (y : Fin n → Fin d) :
    Exponents n d r :=
  fun v => ⟨(univ.filter fun i : ↥s => (y i.val, b i) = v).card,
    Nat.lt_succ_of_le ((card_filter_le ..).trans (by simpa using s.card_le_univ))⟩

def monomial (M : Fin r → Fin d → K) (e : Exponents n d r) : K :=
  ∏ v : Fin d × Fin r, M v.2 v.1 ^ (e v).val

theorem prod_monomial (s : Finset (Fin n)) (M : Fin r → Fin d → K)
    (b : ↥s → Fin r) (y : Fin n → Fin d) :
    (∏ i : ↥s, M (b i) (y i.val)) = monomial M (powers s b y) := by
  simpa [monomial, powers] using (Finset.prod_fiberwise' univ
    (fun i : ↥s => (y i.val, b i)) (fun v => M v.2 v.1)).symm

abbrev Pick (n a : ℕ) := {s : Finset (Fin n) // s.card = a}
abbrev Tag (s : Finset (Fin n)) (d r : ℕ) := Exponents n d r × (↥(sᶜ) → Fin d)
abbrev Index (n a d r : ℕ) := Σ s : Pick n a, (↥s.val → Fin r) × Tag s.val d r

def tag (s : Finset (Fin n)) (b : ↥s → Fin r) (y : Fin n → Fin d) : Tag s d r :=
  (powers s b y, fun i => y i.val)

/-- The coefficient vectors are indicators, one per selection, basis word,
exponent table and complementary coordinate word. -/
def vec (K : Type*) [Field K] (idx : Index n a d r) : (Fin n → Fin d) → K :=
  fun y => if tag idx.1.val idx.2.1 y = idx.2.2 then 1 else 0

theorem count_index (n a d r : ℕ) :
    Fintype.card (Index n a d r) ≤ 2^n * (r^a * ((n+1)^(d*r) * d^(n-a))) := by
  rw [Fintype.card_sigma]
  calc
    _ = ∑ _s : Pick n a, r^a * ((n+1)^(d*r) * d^(n-a)) := by
      refine sum_congr rfl fun s _ => ?_
      simp [Tag, Exponents, s.property]
    _ ≤ _ := by
      rw [sum_const, card_univ, smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (by simp))

/-- Pad a basis to r columns. This also works when r or the rank is zero. -/
theorem columns (U : Submodule K (Fin d → K)) (hr : finrank K U ≤ r) :
    ∃ M : Fin r → Fin d → K, U ≤ span K (Set.range M) := by
  obtain ⟨f, _, hf, _⟩ := exists_fun_fin_finrank_span_eq K (U : Set (Fin d → K))
  let t := finrank K (span K (U : Set (Fin d → K)))
  have ht : t ≤ r :=
    (congrArg (fun W : Submodule K (Fin d → K) => finrank K W) (span_eq U)).le.trans hr
  let M : Fin r → Fin d → K := fun j => if h : j.val < t then f ⟨j.val, h⟩ else 0
  refine ⟨M, ?_⟩
  calc
    U = span K (Set.range f) := (hf.trans (span_eq U)).symm
    _ ≤ span K (Set.range M) := by
      apply span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨Fin.castLE ht i, by simp [M, show i.val < t from i.isLt]⟩

theorem expansion (x : Fin n → Fin d → K) (s : Finset (Fin n)) (hs : s.card = a)
    (M : Fin r → Fin d → K) (w : ↥s → Fin r → K)
    (hw : ∀ i : ↥s, ∑ j, w i j • M j = x i.val) :
    pureSlots x = ∑ b : ↥s → Fin r, ∑ u : Tag s d r,
      ((∏ i : ↥s, w i (b i)) * monomial M u.1 * ∏ i : ↥(sᶜ), x i.val (u.2 i)) •
        vec (a := a) K ⟨⟨s, hs⟩, b, u⟩ := by
  funext y
  simp only [sum_apply, Pi.smul_apply, smul_eq_mul, vec, mul_ite, mul_one, mul_zero,
    Fintype.sum_ite_eq]
  unfold pureSlots
  rw [← prod_mul_prod_compl s,
    prod_subtype s (p := fun i => i ∈ s) (fun _ => Iff.rfl),
    prod_subtype (sᶜ) (p := fun i => i ∈ sᶜ) (fun _ => Iff.rfl)]
  have hword : (∏ i : ↥s, x i.val (y i.val)) =
      ∏ i : ↥s, ∑ j, w i j * M j (y i.val) := by
    refine prod_congr rfl fun i _ => ?_
    simpa only [sum_apply, Pi.smul_apply, smul_eq_mul] using (congrFun (hw i) (y i.val)).symm
  rw [hword, Fintype.prod_sum (κ := fun _ => Fin r)
    (fun (i : ↥s) j => w i j * M j (y i.val)), Finset.sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [prod_mul_distrib, prod_monomial]
  rfl

theorem containment :
    slotSpan K n a d r ≤ span K (Set.range (vec (n := n) (a := a) (d := d) (r := r) K)) := by
  apply span_le.mpr
  rintro _ ⟨x, s, U, rfl, hs, hr, hx⟩
  obtain ⟨p, hp, ha⟩ := Finset.exists_subset_card_eq hs
  obtain ⟨M, hM⟩ := columns U hr
  have hcoeff (i : ↥p) : ∃ w : Fin r → K, ∑ j, w j • M j = x i.val :=
    (Submodule.mem_span_range_iff_exists_fun K).mp (hM (hx ⟨i.val, hp i.property⟩))
  choose w hw using hcoeff
  rw [expansion x p ha M w hw]
  apply Submodule.sum_mem
  intro b _
  apply Submodule.sum_mem
  intro u _
  apply Submodule.smul_mem
  exact subset_span ⟨_, rfl⟩

end SlotCount

open SlotCount in
theorem slot_span_bound (K : Type*) [Field K] (n a d r : ℕ) :
    finrank K (slotSpan K n a d r) ≤ 2^n * (n+1)^(d*r) * r^a * d^(n-a) := by
  refine (Submodule.finrank_mono containment).trans ((finrank_range_le_card _).trans ?_)
  exact (count_index n a d r).trans (le_of_eq (by ac_rfl))

/-- Uniform dimension fraction. In the small-error case use n = t - j,
a = 2*d^3 - j and b = d^3. -/
theorem slot_span_fraction (K : Type*) [Field K] {b t : ℕ}
    (hd : 0 < d) (hr : r ≤ d) (hb : b ≤ a) (ha : a ≤ n) (hn : n ≤ t) :
    (finrank K (slotSpan K n a d r) : ℝ) / (d : ℝ)^n ≤
      2^t * ((t : ℝ)+1)^(d*r) * ((r : ℝ)/d)^b := by
  have hzero : (0 : ℝ) < d := by exact_mod_cast hd
  calc
    _ ≤ (2^n * ((n : ℝ)+1)^(d*r) * (r : ℝ)^a * (d : ℝ)^(n-a)) / (d : ℝ)^n := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast slot_span_bound K n a d r
    _ = 2^n * ((n : ℝ)+1)^(d*r) * ((r : ℝ)/d)^a := by
      rw [div_pow, ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity),
        mul_assoc _ ((d : ℝ)^(n-a)), ← pow_add, Nat.sub_add_cancel ha]
    _ ≤ _ := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact pow_le_pow_right₀ (by norm_num) hn
        · exact pow_le_pow_left₀ (by positivity) (add_le_add_left (by exact_mod_cast hn) _) _
      · exact pow_le_pow_of_le_one (by positivity) ((div_le_one hzero).mpr (by exact_mod_cast hr)) hb

end
end ArithmeticBroadcast

#print axioms ArithmeticBroadcast.compressed_mem_slotSpan
#print axioms ArithmeticBroadcast.slot_span_bound
#print axioms ArithmeticBroadcast.slot_span_fraction
