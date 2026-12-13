module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P124

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p38r3 : List Pick := [((Quad.plus mde (Quad.plus mat (Quad.opposite mI))),[])]
def w34p38r6 : List Pick := (choose 61 md [((Quad.plus mcb (Quad.opposite mI)),[])])
def w34p38r2 : List Pick := (choose 20 mc (choose 17 mt (choose 15 me [((Quad.plus mdb (Quad.plus mag (Quad.opposite mI))),[])])))
def w34p38r5 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p38r8 : List Pick := (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))
def w34p38r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))

def w34p38rules : Rules := [[98, 122], [100, 122], [34, 106], [40, 140], [20, 106], [24, 142], [26, 142]]

private def w34p38tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.split [.leaf 98313,.leaf 12980742617818157744238171548454957,.leaf 2192252631922343470551987796344650424935023546487,.leaf 1461501770381313698282255733291780569962786164853,.leaf 131008719053007221250327021486047183933485,.leaf 65617,.leaf 18446745800286507125,.leaf 65653],.leaf 0,.leaf 2,.leaf 0],.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 1099511728245,.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.split [.leaf 98313,.leaf 6,.split [.leaf 98313,.leaf 465436459646895803364118539,.leaf 8,.leaf 8,.leaf 10,.leaf 10,.leaf 8,.leaf 8,.leaf 12,.leaf 12,.leaf 8,.leaf 8,.leaf 10,.leaf 10,.leaf 8,.leaf 8],.leaf 6,.leaf 7808728014144476659285721878728731,.leaf 6,.leaf 18446745800286507125,.leaf 6],.leaf 0,.leaf 2,.leaf 0],.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.leaf 310693954375935831388032117,.leaf 0,.leaf 2,.leaf 0],.leaf 65635,.leaf 65671]]]

private theorem w34p38check : Rejected w34p38rules [w34p38r3,w34p38r6,w34p38r2,w34p38r5,w34p38r8,w34p38r1] :=
  certify _ _ w34p38tree (by decide +kernel)

theorem w34p38 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p38rules)
    (h3 : D.d * D.e + (D.a * (1-D.c) + (-1)) = 0)
    (h6 : f 61 * D.d + (D.c * (1-D.a) + (-1)) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (f 15 * D.e + (D.d * (1-D.a) + (D.a * D.g + (-1))))) = 0)
    (h5 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h8 : f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    : False := by
  apply w34p38check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mde.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 61)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) (by decide) h8
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1

end Letac.Wide
