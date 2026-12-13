module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place24P3

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w25p37r3 : List Pick := [((Quad.plus mcd (Quad.plus mag (Quad.opposite mI))),[])]
def w25p37r2 : List Pick := (choose 15 md [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])])
def w25p37r4 : List Pick := (choose 29 md [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])])

def w25p37rules : Rules := []

private def w25p37tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.leaf 1108101662729]]]

private theorem w25p37check : Rejected w25p37rules [w25p37r3,w25p37r2,w25p37r4] :=
  certify _ _ w25p37tree (by decide +kernel)

theorem w25p37 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w25p37rules)
    (h3 : D.c * D.d + (D.a * D.g + (-1)) = 0)
    (h2 : f 15 * D.d + (D.c * (1-D.a) + (D.a * D.e + (-1))) = 0)
    (h4 : f 29 * D.d + (D.c * D.g + (D.a * (1-D.c) + (-1))) = 0)
    : False := by
  apply w25p37check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact finish ((D.rep_mcd.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 15)) (by decide) h2
  · exact finish (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 29)) (by decide) h4

end Letac.Wide
