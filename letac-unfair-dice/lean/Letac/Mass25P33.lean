module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P193

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w25p33r3 : List Pick := [((Quad.plus mcd (Quad.plus mag (Quad.opposite mI))),[])]
def w25p33r1 : List Pick := (choose 10 mg [((Quad.plus mcb (Quad.plus mad (Quad.opposite mI))),[])])

def w25p33rules : Rules := []

private def w25p33tree : Tree :=
  .split [.split [.leaf 98313,.leaf 18446745203286115407]]

private theorem w25p33check : Rejected w25p33rules [w25p33r3,w25p33r1] :=
  certify _ _ w25p33tree (by decide +kernel)

theorem w25p33 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w25p33rules)
    (h3 : D.c * D.d + (D.a * D.g + (-1)) = 0)
    (h1 : f 10 * D.g + (D.c * (1-D.a) + (D.a * D.d + (-1))) = 0)
    : False := by
  apply w25p33check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl
  · exact finish ((D.rep_mcd.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mad.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 10)) (by decide) h1

end Letac.Wide
