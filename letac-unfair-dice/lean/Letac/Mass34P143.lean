module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P163

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p143r3 : List Pick := (choose 22 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])])
def w34p143r5 : List Pick := (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])])
def w34p143r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p143r2 : List Pick := (choose 20 mc (choose 17 mt (choose 15 me [((Quad.plus mdb (Quad.plus mag (Quad.opposite mI))),[])])))
def w34p143r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p143r7 : List Pick := (choose 61 md (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])])))

def w34p143rules : Rules := [[25, 40], [24, 44], [26, 44], [30, 117], [84, 122], [20, 106]]

private def w34p143tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 309485037779694338579697435,.leaf 2209379515421124889511350947967858172002503298129,.leaf 1099511728191,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 6,.leaf 6,.leaf 464227542690365782020395017,.leaf 311902879907320118770766929,.leaf 6,.leaf 6,.leaf 8,.leaf 8],.split [.leaf 6,.leaf 6,.leaf 2203670655318724795894824640787923986049730155529,.leaf 311902879907320118770766929,.leaf 6,.leaf 6,.leaf 8,.leaf 8],.leaf 87792855857899458425179451990351036879423,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.leaf 620278121863864717187209626689503672480177401493163530568929619,.leaf 65567098417446826205285148861038326531379881340914892497653569455772613984740271098750373975,.leaf 87792855857899458425179451990351036879423,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 1099511727239,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2]]]

private theorem w34p143check : Rejected w34p143rules [w34p143r3,w34p143r5,w34p143r1,w34p143r2,w34p143r6,w34p143r7] :=
  certify _ _ w34p143tree (by decide +kernel)

theorem w34p143 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p143rules)
    (h3 : f 22 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h5 : f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (D.a * D.e + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (f 15 * D.e + (D.d * (1-D.a) + (D.a * D.g + (-1))))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h7 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    : False := by
  apply w34p143check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) (by decide) h3
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h7

end Letac.Wide
