import Rank
import CommonZero
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Logic.Equiv.Prod

/-! Contract all nonroot coordinates against a common vector. Each cut
contributes at most r polynomial conditions, one for each chosen spanning
column. Unlike the high-modulus argument the cuts need not be laminar. -/
namespace ArithmeticBroadcast
open Finset Submodule
noncomputable section

variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] {d r : ℕ}

namespace Contract

abbrev Inside (A : Finset (Option K)) := {k : K // some k ∈ A}
abbrev Outside (A : Finset (Option K)) := {k : K // some k ∉ A}

variable {s : Finset (Fin d)} {A : Finset (Option K)} {n : ℕ}

/-- The fallback index is only used off the cut. -/
def index (a : ↥s) (e : Fin n ≃ (↥A → Fin d)) (u : Inside A → ↥s) : Fin n :=
  e.symm (fun i => Option.elim i.val a.val
    (fun k => if hk : some k ∈ A then (u ⟨k,hk⟩).val else a.val))

def boundary (i : ↥s) (v : Outside A → ↥s) (o : Option K) : Fin d :=
  Option.elim o i.val (fun k => if hk : some k ∈ A then i.val else (v ⟨k,hk⟩).val)

def join (u : Inside A → ↥s) (v : Outside A → ↥s) : K → ↥s :=
  (Equiv.piEquivPiSubtypeProd (fun k => some k ∈ A) (fun _ => ↥s)).symm (u,v)

omit [Fintype K] in
theorem entry (a i : ↥s) (e : Fin n ≃ (↥A → Fin d)) (root : none ∉ A)
    (f : (Option K → Fin d) → ℂ) (u : Inside A → ↥s) (v : Outside A → ↥s) :
    column e f (boundary i v) (index a e u) =
      f (fun o => Option.elim o i.val (fun k => (join u v k).val)) := by
  unfold column index
  rw [Equiv.apply_symm_apply]
  apply congrArg f
  funext o
  cases o with
  | none => simp [root, boundary]
  | some k => by_cases hk : some k ∈ A <;> simp [hk, join, boundary]

theorem weight (x : ↥s → ℂ) (u : Inside A → ↥s) (v : Outside A → ↥s) :
    ∏ k, x (join u v k) = (∏ k, x (u k)) * (∏ k, x (v k)) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun k => some k ∈ A)]
  congr 1
  · refine prod_congr rfl fun k _ => ?_
    simp [join, k.property]
  · refine prod_congr rfl fun k _ => ?_
    simp [join, k.property]

def onColumn (a : ↥s) (e : Fin n ≃ (↥A → Fin d)) (x : ↥s → ℂ) :
    (Fin n → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ u : Inside A → ↥s, f (index a e u) * ∏ k, x (u k)
  map_add' f g := by simp [add_mul, sum_add_distrib]
  map_smul' c f := by simp [mul_assoc, mul_sum]

def polynomial (a : ↥s) (e : Fin n ≃ (↥A → Fin d)) (f : Fin n → ℂ) :
    MvPolynomial (↥s) ℂ :=
  ∑ u : Inside A → ↥s, MvPolynomial.C (f (index a e u)) * ∏ k, MvPolynomial.X (u k)

theorem evaluate (a : ↥s) (e : Fin n ≃ (↥A → Fin d)) (f : Fin n → ℂ)
    (x : ↥s → ℂ) : MvPolynomial.eval x (polynomial a e f) = onColumn a e x f := by
  simp [polynomial, onColumn]

theorem eval_zero (a : ↥s) (e : Fin n ≃ (↥A → Fin d)) (f : Fin n → ℂ)
    (hb : A.Nonempty) (root : none ∉ A) :
    MvPolynomial.eval (fun _ => 0) (polynomial a e f) = 0 := by
  rw [evaluate]
  obtain ⟨o,ho⟩ := hb
  cases o with
  | none => exact (root ho).elim
  | some k =>
    change (∑ u : Inside A → ↥s, f (index a e u) * ∏ _ : Inside A, (0:ℂ)) = 0
    apply sum_eq_zero
    intro u _
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ (⟨k,ho⟩ : Inside A)) rfl)

theorem one_cut (a i : ↥s) (e : Fin n ≃ (↥A → Fin d)) (root : none ∉ A)
    (f : (Option K → Fin d) → ℂ) (x : ↥s → ℂ)
    (h : ∀ b, onColumn a e x (column e f b) = 0) :
    (∑ w : K → ↥s, f (fun o => Option.elim o i.val (fun k => (w k).val)) *
      ∏ k, x (w k)) = 0 := by
  let split := Equiv.piEquivPiSubtypeProd (fun k => some k ∈ A) (fun _ => ↥s)
  rw [← Equiv.sum_comp split.symm (fun w : K → ↥s =>
    f (fun o => Option.elim o i.val (fun k => (w k).val)) * ∏ k, x (w k)),
    Fintype.sum_prod_type, Finset.sum_comm]
  apply sum_eq_zero
  intro v _
  refine Eq.trans ?_ (mul_eq_zero_of_left (h (boundary i v)) (∏ k, x (v k)))
  change _ = (∑ u : Inside A → ↥s, column e f (boundary i v) (index a e u) *
    ∏ k, x (u k)) * ∏ k, x (v k)
  rw [sum_mul]
  refine sum_congr rfl fun u _ => ?_
  change f (fun o => Option.elim o i.val (fun k => (join u v k).val)) *
    (∏ k, x (join u v k)) = _
  rw [entry a i e root, weight, mul_assoc]

end Contract

theorem vanishing_contraction_sum (s : Finset (Fin d)) (A : I → Finset (Option K))
    (hb : ∀ i, (A i).Nonempty) (root : ∀ i, none ∉ A i)
    (n : I → ℕ) (e : ∀ i, Fin (n i) ≃ (↥(A i) → Fin d))
    (parts : I → (Option K → Fin d) → ℂ)
    (small : (∑ i, cutRank (e i) (parts i)) < s.card) :
    ∃ x : ↥s → ℂ, x ≠ 0 ∧ ∀ i : ↥s,
      (∑ u : K → ↥s, (∑ l, parts l (fun o => Option.elim o i.val (fun k => (u k).val))) *
        ∏ k, x (u k)) = 0 := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp ((Nat.zero_le _).trans_lt small)
  let a₀ : ↥s := ⟨a,ha⟩
  let U (l : I) := span ℂ (Set.range (column (e l) (parts l)))
  let dims (l : I) := cutRank (e l) (parts l)
  choose M hM using fun l => SlotCount.columns (r := dims l) (U l) le_rfl
  let f (j : Σ l, Fin (dims l)) := Contract.polynomial a₀ (e j.1) (M j.1 j.2)
  obtain ⟨x,hx,hf⟩ := common_zero f
    (fun j => Contract.eval_zero _ _ _ (hb j.1) (root j.1))
    (by simpa only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_coe, dims] using small)
  refine ⟨x,hx,fun i => ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_eq_zero
  intro l _
  apply Contract.one_cut a₀ i (e l) (root l)
  have hk : span ℂ (Set.range (M l)) ≤ LinearMap.ker (Contract.onColumn a₀ (e l) x) := by
    apply span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact LinearMap.mem_ker.mpr ((Contract.evaluate a₀ (e l) (M l k) x).symm.trans (hf ⟨l,k⟩))
  exact fun b => LinearMap.mem_ker.mp (hk (hM l (subset_span (Set.mem_range_self b))))

theorem vanishing_contraction (s : Finset (Fin d)) (A : I → Finset (Option K))
    (hb : ∀ i, (A i).Nonempty) (root : ∀ i, none ∉ A i)
    (n : I → ℕ) (e : ∀ i, Fin (n i) ≃ (↥(A i) → Fin d))
    (parts : I → (Option K → Fin d) → ℂ)
    (rank : ∀ i, cutRank (e i) (parts i) ≤ r)
    (small : Fintype.card I * r < s.card) :
    ∃ x : ↥s → ℂ, x ≠ 0 ∧ ∀ i : ↥s,
      (∑ u : K → ↥s, (∑ l, parts l (fun o => Option.elim o i.val (fun k => (u k).val))) *
        ∏ k, x (u k)) = 0 := by
  apply vanishing_contraction_sum s A hb root n e parts
  refine lt_of_le_of_lt ?_ small
  simpa only [card_univ, smul_eq_mul] using
    (sum_le_card_nsmul univ (fun i => cutRank (e i) (parts i)) r (fun i _ => rank i))

#print axioms vanishing_contraction_sum
#print axioms vanishing_contraction
end
end ArithmeticBroadcast
