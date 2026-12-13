import High

/-! Use the actual column space of each cut flattening. Fixing the
complement of that cut separately in each slot turns the word into
a pure tensor of columns. The full slotSpan kernel is a local condition
on the permutation coefficients, independent of the input. -/
namespace ArithmeticBroadcast
open Finset Equiv
noncomputable section
variable {I S D V : Type} [DecidableEq S] {t m r n : ℕ}

def column {B : Finset S} (e : Fin n ≃ (↥B → D))
    (f : (S → D) → ℂ) (x : S → D) (k : Fin n) : ℂ :=
  f (fun s => if hs : s ∈ B then e k ⟨s, hs⟩ else x s)

def cutRank {B : Finset S} (e : Fin n ≃ (↥B → D)) (f : (S → D) → ℂ) :=
  Module.finrank ℂ (Submodule.span ℂ (Set.range (column e f)))

def killsSpan (a : Perm (Fin t) → ℤ) (m n r : ℕ) : Prop :=
  ∀ v ∈ slotSpan ℂ t m n r, ∀ y : Fin t → Fin n,
    ∑ p : Perm (Fin t), (a p : ℂ) * v (fun j => y (p j)) = 0

theorem rank_kills {B : Finset S} (e : Fin n ≃ (↥B → D))
    (a : Perm (Fin t) → ℤ) (kernel : killsSpan a m n r)
    (f : (S → D) → ℂ) (hr : cutRank e f ≤ r)
    (w : Fin t → (S → D) → ℂ) (s : Finset (Fin t)) (hs : m ≤ s.card)
    (same : ∀ j ∈ s, w j = f) :
    slotMap B (fun p => (a p : ℂ)) (slotWord w) = 0 := by
  funext x
  let cols := fun j => column e (w j) (fun i => x i j)
  let U := Submodule.span ℂ (Set.range (column e f))
  have mem : pureSlots cols ∈ slotSpan ℂ t m n r := by
    apply Submodule.subset_span
    refine ⟨cols, s, U, rfl, hs, hr, ?_⟩
    intro j
    unfold cols
    rw [same j.val j.property]
    exact Submodule.subset_span (Set.mem_range_self _)
  let y := fun j => e.symm (fun i : ↥B => x i.val j)
  refine Eq.trans ?_ (kernel _ mem y)
  unfold slotMap
  apply sum_congr rfl
  intro p _
  apply congrArg ((a p : ℂ) * ·)
  unfold slotWord pureSlots
  apply prod_congr rfl
  intro j _
  apply congrArg (w j)
  funext i
  by_cases h : i ∈ B <;> simp [move, y, h]

variable [Fintype I] [DecidableEq I] [NormedAddCommGroup V]
theorem high_of_cut_ranks {b q H R m d r : ℕ} {ε T : ℝ}
    (hL : 0 < Fintype.card I) (hr : 0 < r) (hrd : r * 2^(40*Fintype.card I) ≤ d)
    (ht : t = 4 * Fintype.card I * d^3) (hm : m = 2*d^3)
    (hε : 0 ≤ ε) (he : ε * 2^(20*Fintype.card I) ≤ 1) (hT : 0 < T)
    (A : I → Finset S) (a : I → Perm (Fin t) → ℤ)
    (lam : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i ∨ Disjoint (A i) (A j))
    (cl : ∀ i, central (a i)) (coef : ∀ i p, (a i p).natAbs ≤ t.factorial)
    (z g : (S → D) → ℤ) (parts : I → (S → D) → ℂ)
    (hz : ∀ v, (z v : ℂ) = ∑ i, parts i v)
    (n : I → ℕ) (e : ∀ i, Fin (n i) ≃ (↥(A i) → D))
    (rank : ∀ i, cutRank (e i) (parts i) ≤ r)
    (kernel : ∀ i, killsSpan (a i) m (n i) r)
    (hv : ∀ v, (z v + 2^(b+q)*g v).natAbs ≤ R)
    (height : (t.factorial^2)^(Fintype.card I) * R^t ≤ 2^((b+H)*t))
    (P : I → V →+ V) (Y : (Fin t → Bool) → V)
    (view : V → Grid S D t → ℂ) (detect : ∀ v, view v = 0 → v = 0)
    (scaled : ∀ i v x, test A a i (view v) x = (t.factorial : ℂ) * view (P i v) x)
    (input : view (∑ w, Y w) =
      slotWord (fun _ v => ((z v + 2^(b+q)*g v : ℤ) : ℂ)))
    (lower : T * (1-ε)^t ≤ ‖∑ w, Y w‖) (upper : ∀ w, ‖Y w‖ ≤ T * ε^(errors w))
    (lip : ∀ i x y, ‖P i x - P i y‖ ≤ ‖x - y‖)
    (bad : ∀ i x, ‖x - P i x‖ ≤ ‖x‖)
    (energy : ∀ i w, errors w < d^3 →
      ‖Y w - P i (Y w)‖^2 ≤ ‖Y w‖^2 *
        ((Module.finrank ℂ (slotSpan ℂ (t-errors w) (2*d^3-errors w) d r) : ℝ) /
          (d : ℝ)^(t-errors w))) :
    q ≤ b + 2*H := by
  have mass (i : I) : ∑ p, (a i p).natAbs ≤ t.factorial^2 := by
    refine (sum_le_card_nsmul univ _ t.factorial (fun p _ => coef i p)).trans ?_
    simp [Fintype.card_perm, pow_two]
  refine high_of_local_estimates hL hr hrd ht hm hε he hT A a lam cl mass z g parts hz
    ?_ hv height P Y view detect (Nat.factorial_pos t) scaled input lower upper lip bad energy
  intro w i many
  apply rank_kills (e i) (a i) (kernel i) (parts i) (rank i) _
    (univ.filter fun j => w j = some i) many
  intro j hj
  simp [(mem_filter.mp hj).2]

#print axioms high_of_cut_ranks
end
end ArithmeticBroadcast
