module
public import Letac.Forced
@[expose] public section
namespace Letac
set_option maxHeartbeats 4000000 in
theorem forbid3 (a b t x0 x1 x2 w0 w1 w2 : ℝ)
    (ha : 0 < a ∧ a < 1) (hb : a+b = 1) (hl : 4*t ≤ 1)
    (p0 : 0 < b ∧ b < 1 ∧ 0 < t ∧ t < b ∧ t < a ∧ a+b < 1+t)
    (p1 : 0 < x0 ∧ x0 < 1 ∧ 0 < w0 ∧ w0 < x0 ∧ w0 < a ∧ a+x0 < 1+w0)
    (p2 : 0 < x1 ∧ x1 < 1 ∧ 0 < w1 ∧ w1 < x1 ∧ w1 < a ∧ a+x1 < 1+w1)
    (p3 : 0 < x2 ∧ x2 < 1 ∧ 0 < w2 ∧ w2 < x2 ∧ w2 < a ∧ a+x2 < 1+w2)
    (c02 : (b = x1 ∧ t = w1) ∨ (t < w1 ∧ b-t < x1-w1) ∨ (w1 < t ∧ x1-w1 < b-t))
    (c03 : (b = x2 ∧ t = w2) ∨ (t < w2 ∧ b-t < x2-w2) ∨ (w2 < t ∧ x2-w2 < b-t))
    (c12 : (x0 = x1 ∧ w0 = w1) ∨ (w0 < w1 ∧ x0-w0 < x1-w1) ∨ (w1 < w0 ∧ x1-w1 < x0-w0))
    (c13 : (x0 = x2 ∧ w0 = w2) ∨ (w0 < w2 ∧ x0-w0 < x2-w2) ∨ (w2 < w0 ∧ x2-w2 < x0-w0))
    (c23 : (x1 = x2 ∧ w1 = w2) ∨ (w1 < w2 ∧ x1-w1 < x2-w2) ∨ (w2 < w1 ∧ x2-w2 < x1-w1))
    (h0 : w0 + (x1) = 1 ∨ w0 + (x2) = 1 ∨ w0 + (x1 + x2) = 1)
    (h1 : w1 + (x0) = 1 ∨ w1 + (x2) = 1 ∨ w1 + (x0 + x2) = 1)
    (h2 : w2 + (x0) = 1 ∨ w2 + (x1) = 1 ∨ w2 + (x0 + x1) = 1)
    (hk : t + (x0) = 1 ∨ t + (x1) = 1 ∨ t + (x0 + x1) = 1 ∨ t + (x2) = 1 ∨ t + (x0 + x2) = 1 ∨ t + (x1 + x2) = 1 ∨ t + (x0 + x1 + x2) = 1)
    (hf : ((a = x0 ∧ w0 = a-t) ∨ (a = x1 ∧ w1 = a-t) ∨ (a = x2 ∧ w2 = a-t)) ∨ (a=b ∧ 4*t=1 ∧ 2*w0=x0 ∧ 2*w1=x1 ∧ 2*w2=x2)) : False := by
  grind -ring (splits := 40)

end Letac
