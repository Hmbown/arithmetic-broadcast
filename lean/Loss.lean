import Height

namespace ArithmeticBroadcast
/-- Bits lost by the applicable finite cut-rank bound. -/
def lossBits (d L b q : ℕ) :=
  if q ≤ b + 2 * paperHeight d (4*L*d^3) L then 1+2*b else 40*L
end ArithmeticBroadcast
