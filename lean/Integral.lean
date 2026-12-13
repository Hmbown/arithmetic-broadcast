import Mathlib.RepresentationTheory.Character
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed

/-! Every character of the symmetric group takes values in the integers.
A generator of a cyclic subgroup of permutations is conjugate to every
other generator. Averaging the character over that subgroup therefore
gives rationality by induction on the order. Algebraic integrality then
suffices. No decomposition into irreducibles is needed here. -/
namespace ArithmeticBroadcast
open Equiv Equiv.Perm Finset
variable {t : ℕ}

private theorem coprime_cycle_type (g : Perm (Fin t)) (n : ℕ)
    (hc : n.Coprime (orderOf g)) : (g ^ n).cycleType = g.cycleType := by
  induction g using cycle_induction_on with
  | base_one => simp
  | base_cycles g hg =>
    rw [(hg.pow_iff.mpr hc).cycleType, hg.cycleType, support_pow_coprime hc]
  | induction_disjoint g h hd _ ig ih =>
    rw [hd.orderOf] at hc
    rw [hd.commute.mul_pow, (hd.pow_disjoint_pow n n).cycleType_mul, hd.cycleType_mul,
      ig (hc.of_dvd_right (Nat.dvd_lcm_left ..)), ih (hc.of_dvd_right (Nat.dvd_lcm_right ..))]

private theorem generator_conj {g h : Perm (Fin t)} (hh : h ∈ Subgroup.zpowers g)
    (ho : orderOf h = orderOf g) : IsConj g h := by
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff ..).mp (mem_powers_iff_mem_zpowers.mpr hh)
  rw [orderOf_pow, Nat.div_eq_self] at ho
  have hc : n.Coprime (orderOf g) := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    exact ho.resolve_left (orderOf_pos _).ne'
  exact isConj_of_cycleType_eq (coprime_cycle_type g n hc).symm

private theorem integral_of_scaled_int {x : ℂ} (hx : IsIntegral ℤ x)
    {n : ℕ} (hn : n ≠ 0) {z : ℤ} (he : n * x = (z : ℂ)) :
    ∃ a : ℤ, x = (a : ℂ) := by
  let q : ℚ := z / (n : ℚ)
  have hq : algebraMap ℚ ℂ q = x := by
    simp only [q, map_div₀, map_intCast, map_natCast]
    exact (div_eq_iff (by exact_mod_cast hn)).mpr (by rw [mul_comm, he])
  have hi : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B := ℂ)).mp (hq.symm ▸ hx)
  let : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  refine ⟨a, ?_⟩
  rw [← hq, ← ha]
  simp

private theorem int_sum {J : Type} (s : Finset J) (f : J → ℂ)
    (h : ∀ j ∈ s, ∃ z : ℤ, f j = (z : ℂ)) : ∃ a : ℤ, ∑ j ∈ s, f j = (a : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨a, ha⟩ := ih (fun k hk => h k (mem_insert_of_mem hk))
    obtain ⟨b, hb⟩ := h j (mem_insert_self ..)
    exact ⟨b + a, by rw [sum_insert hj, ha, hb, Int.cast_add]⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

private theorem perm_character_step (ρ : Representation ℂ (Perm (Fin t)) V) (g : Perm (Fin t))
    (ih : ∀ y : Perm (Fin t), orderOf y < orderOf g → ∃ z : ℤ, ρ.character y = (z : ℂ)) :
    ∃ z : ℤ, ρ.character g = (z : ℂ) := by
  classical
  let H := Subgroup.zpowers g
  let σ : Representation ℂ H V := ρ.comp H.subtype
  let s : Finset H := univ.filter (fun y => orderOf y.val = orderOf g)
  have hs : s.card ≠ 0 := (card_pos.mpr (show s.Nonempty from
    ⟨⟨g, Subgroup.mem_zpowers g⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)).ne'
  have hg : ∑ y ∈ s, σ.character y = (s.card : ℂ) * ρ.character g := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    change ρ.character y.val = _
    obtain ⟨u, hu⟩ := isConj_iff.mp (generator_conj y.property (mem_filter.mp hy).2)
    rw [← hu, ρ.char_conj]
  have small (y : H) (hy : y ∈ sᶜ) : ∃ z : ℤ, σ.character y = (z : ℂ) := by
    apply ih y.val
    exact lt_of_le_of_ne (Nat.le_of_dvd (orderOf_pos g) (orderOf_dvd_of_mem_zpowers y.property))
      (fun he => mem_compl.mp hy (mem_filter.mpr ⟨mem_univ _, he⟩))
  obtain ⟨z, hz⟩ := int_sum _ _ small
  have hn : (Nat.card H : ℂ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := H)).ne'
  let : Invertible (Nat.card H : ℂ) := invertibleOfNonzero hn
  have avg := σ.card_inv_mul_sum_char_eq_finrank
  have total := congrArg (fun x => (Nat.card H : ℂ) * x) avg
  rw [mul_inv_cancel_left₀ hn, ← sum_add_sum_compl s, hg, hz] at total
  apply integral_of_scaled_int (ρ.isIntegral_character g) hs
    (z := (Nat.card H : ℤ) * (Module.finrank ℂ σ.invariants : ℤ) - z)
  simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] using eq_sub_of_add_eq total

theorem perm_trace_int (ρ : Representation ℂ (Perm (Fin t)) V) (g : Perm (Fin t)) :
    ∃ z : ℤ, LinearMap.trace ℂ V (ρ g) = (z : ℂ) := by
  suffices h : ∀ n : ℕ, ∀ y : Perm (Fin t), orderOf y = n →
      ∃ z : ℤ, ρ.character y = (z : ℂ) from h _ g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy
    exact perm_character_step ρ y (fun x hx => ih _ (hx.trans_eq hy) x rfl)

#print axioms perm_trace_int
end ArithmeticBroadcast
