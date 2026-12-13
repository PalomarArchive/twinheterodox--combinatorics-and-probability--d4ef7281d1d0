module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place33P10

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p183r2 : List Pick := [((Quad.plus mce (Quad.plus mag (Quad.opposite mI))),[])]
def w34p183r3 : List Pick := [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])]
def w34p183r4 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])]
def w34p183r1 : List Pick := (choose 13 mc (choose 10 mt [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p183r5 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])]))

def w34p183rules : Rules := [[20, 106]]

private def w34p183tree : Tree :=
  .split [.split [.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 309485028556321202213325851,.leaf 0,.leaf 0],.leaf 309485037851750815926160667,.leaf 18446745740156963867]]]]

private theorem w34p183check : Rejected w34p183rules [w34p183r2,w34p183r3,w34p183r4,w34p183r1,w34p183r5] :=
  certify _ _ w34p183tree (by decide +kernel)

theorem w34p183 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p183rules)
    (h2 : D.c * D.e + (D.a * D.g + (-1)) = 0)
    (h3 : D.d * D.g + (D.a * (1-D.c) + (-1)) = 0)
    (h4 : D.c * (1-D.a) + (D.d * D.e + (-1)) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h5 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1)))) = 0)
    : False := by
  apply w34p183check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) (by decide) h2
  · exact finish ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) (by decide) h4
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h5

end Letac.Wide
