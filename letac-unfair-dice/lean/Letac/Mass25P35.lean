module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis25P32

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w25p35r3 : List Pick := [((Quad.plus mce (Quad.plus mag (Quad.opposite mI))),[])]
def w25p35r1 : List Pick := (choose 9 me [((Quad.plus mcb (Quad.plus mad (Quad.opposite mI))),[])])
def w25p35r4 : List Pick := (choose 30 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])])

def w25p35rules : Rules := []

private def w25p35tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.leaf 311902879979377141578172425]]]

private theorem w25p35check : Rejected w25p35rules [w25p35r3,w25p35r1,w25p35r4] :=
  certify _ _ w25p35tree (by decide +kernel)

theorem w25p35 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w25p35rules)
    (h3 : D.c * D.e + (D.a * D.g + (-1)) = 0)
    (h1 : f 9 * D.e + (D.c * (1-D.a) + (D.a * D.d + (-1))) = 0)
    (h4 : f 30 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1))) = 0)
    : False := by
  apply w25p35check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact finish ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mad.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 9)) (by decide) h1
  · exact finish (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 30)) (by decide) h4

end Letac.Wide
