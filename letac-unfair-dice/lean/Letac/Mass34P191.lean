module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P121

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p191r4 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])]
def w34p191r3 : List Pick := (choose 22 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])])
def w34p191r5 : List Pick := (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])])
def w34p191r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mdb (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p191r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL [((Quad.plus mabL (Quad.opposite mIL)),[])])))

def w34p191rules : Rules := [[44, 85], [10, 44], [12, 44], [40, 44]]

private def w34p191tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 0,.split [.leaf 98313,.split [.leaf 98311,.leaf 27670117231550894107,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 6,.leaf 6]]]]

private theorem w34p191check : Rejected w34p191rules [w34p191r4,w34p191r3,w34p191r5,w34p191r2,w34p191r0] :=
  certify _ _ w34p191tree (by decide +kernel)

theorem w34p191 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p191rules)
    (h4 : D.c * (1-D.a) + (D.d * D.e + (-1)) = 0)
    (h3 : f 22 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h5 : f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.g + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (D.a * (1-D.a) + (-1)))) = 0)
    : False := by
  apply w34p191check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) (by decide) h4
  · exact finish (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) (by decide) h3
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) (by decide) h5
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0

end Letac.Wide
