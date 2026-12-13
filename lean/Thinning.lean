import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! A finite coloring argument. Delete one endpoint per monochromatic
conflict and take a largest remaining color class. This avoids probability
spaces and only loses a constant in the final small-denominator bound. -/
namespace ArithmeticBroadcast
open Finset
variable {d C : ℕ} {V : Type}

private theorem collisions (i j : Fin d) (ne : i ≠ j) :
    (univ.filter fun f : Fin d → Fin C => f i = f j).card * C ≤
      Fintype.card (Fin d → Fin C) := by
  let D := univ.filter fun f : Fin d → Fin C => f i = f j
  let code (x : ↥D × Fin C) := Function.update x.1.val i x.2
  have hinj : Function.Injective code := by
    rintro ⟨⟨f,hf⟩,a⟩ ⟨⟨g,hg⟩,b⟩ eq
    change Function.update f i a = Function.update g i b at eq
    have hab : a = b := by simpa using congrFun eq i
    have same (k) (h : k ≠ i) : f k = g k := by simpa [h] using congrFun eq k
    have hfg : f = g := by
      funext k
      by_cases h : k = i
      · rw [h, (mem_filter.mp hf).2, (mem_filter.mp hg).2, same j ne.symm]
      · exact same k h
    subst g
    subst b
    rfl
  simpa only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, D] using Fintype.card_le_of_injective code hinj

private theorem few_collisions (pos : 0 < C) (edges : Finset V) (u v : V → Fin d)
    (ne : ∀ e ∈ edges, u e ≠ v e) :
    ∃ f : Fin d → Fin C, (edges.filter fun e => f (u e) = f (v e)).card * C ≤ edges.card := by
  let : Nonempty (Fin C) := ⟨⟨0,pos⟩⟩
  have bound :
      ∑ f : Fin d → Fin C, (edges.filter fun e => f (u e) = f (v e)).card * C ≤
        ∑ _f : Fin d → Fin C, edges.card := by
    have aux {Y : Type} (s : Finset Y) (p : Y → Prop) [DecidablePred p] :
        (s.filter p).card = ∑ i ∈ s, if p i then (1:ℕ) else 0 := by
      rw [← sum_filter]; simp
    simp only [← sum_mul, aux]
    rw [sum_comm, sum_mul]
    simp only [← aux, sum_const, card_univ, nsmul_eq_mul]
    calc
      _ ≤ ∑ _e ∈ edges, Fintype.card (Fin d → Fin C) :=
        sum_le_sum fun e h => collisions _ _ (ne e h)
      _ = _ := by simp [mul_comm]
  by_contra! h
  exact (not_lt.mpr bound) (sum_lt_sum_of_nonempty univ_nonempty (fun f _ => h f))

theorem thin_labels (pos : 0 < C) (edges : Finset V) (u v : V → Fin d)
    (ne : ∀ e ∈ edges, u e ≠ v e) (bad : Finset (Fin d))
    (few : 4 * edges.card ≤ C * d) (small : 4 * bad.card ≤ d) :
    ∃ s : Finset (Fin d), d ≤ 2*C*s.card ∧ (∀ i ∈ s, i ∉ bad) ∧
       ∀ e ∈ edges, u e ∈ s → v e ∉ s := by
  obtain ⟨f, hf⟩ := few_collisions pos edges u v ne
  let mono := edges.filter fun e => f (u e) = f (v e)
  have hm : 4 * mono.card ≤ d := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_assoc, Nat.mul_comm d]
    exact (Nat.mul_le_mul_left 4 hf).trans few
  let live := univ \ (bad ∪ mono.image u)
  have hl : d ≤ 2*live.card := by
    have hh : (bad ∪ mono.image u).card ≤ bad.card + mono.card :=
      (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
    simp only [live, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  let : Nonempty (Fin C) := ⟨⟨0,pos⟩⟩
  let fiber (a : Fin C) := live.filter fun i => f i = a
  obtain ⟨a, _, hmax⟩ := exists_max_image univ (fun a => (fiber a).card) univ_nonempty
  refine ⟨fiber a, ?_, ?_, ?_⟩
  · have hsum : ∑ b, (fiber b).card = live.card := by
      unfold fiber
      rw [sum_card_fiberwise_eq_card_filter]
      simp
    have hh := sum_le_card_nsmul univ (fun b => (fiber b).card) (fiber a).card hmax
    rw [hsum, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    rw [Nat.mul_assoc]
    exact hl.trans (Nat.mul_le_mul_left 2 hh)
  · intro i hi hb
    exact (mem_sdiff.mp (mem_filter.mp hi).1).2 (mem_union_left _ hb)
  · intro e he hu hv
    have hx : e ∈ mono := mem_filter.mpr ⟨he, (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm⟩
    exact (mem_sdiff.mp (mem_filter.mp hu).1).2 (mem_union_right _ (mem_image_of_mem u hx))

#print axioms thin_labels
end ArithmeticBroadcast
