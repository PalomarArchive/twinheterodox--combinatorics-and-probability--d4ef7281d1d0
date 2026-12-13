module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place33P6

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p118r1 : List Pick := (choose 12 md [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])])
def w34p118r2 : List Pick := (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])])
def w34p118r3 : List Pick := (choose 26 md [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])])

def w34p118rules : Rules := [[34, 52]]

private def w34p118tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 98313,.leaf 1099511727131],.split [.leaf 98313,.leaf 0]]]

private theorem w34p118check : Rejected w34p118rules [w34p118r1,w34p118r2,w34p118r3] :=
  certify _ _ w34p118tree (by decide +kernel)

theorem w34p118 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p118rules)
    (h1 : f 12 * D.d + (D.c * (1-D.a) + (D.a * D.e + (-1))) = 0)
    (h2 : f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1))) = 0)
    (h3 : f 26 * D.d + (D.c * D.g + (D.a * (1-D.c) + (-1))) = 0)
    : False := by
  apply w34p118check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 12)) (by decide) h1
  · exact finish (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) (by decide) h2
  · exact finish (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 26)) (by decide) h3

end Letac.Wide
