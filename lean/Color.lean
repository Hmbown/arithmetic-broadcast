import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Finset.Defs

namespace ArithmeticBroadcast

/-- A slot permutation fixing unselected coordinates and preserving each color. -/
def colorFix {t r : ℕ} (s : Finset (Fin t)) (c : Fin t → Fin r) (p : Equiv.Perm (Fin t)) : Prop :=
  (∀ i ∉ s, p i = i) ∧ ∀ i, c (p i) = c i

end ArithmeticBroadcast
