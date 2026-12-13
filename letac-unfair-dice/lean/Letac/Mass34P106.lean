module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P145

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p106r4 : List Pick := [((Quad.plus mcb (Quad.plus mdg (Quad.opposite mI))),[])]
def w34p106r3 : List Pick := (choose 23 mg [((Quad.plus mde (Quad.plus mat (Quad.opposite mI))),[])])
def w34p106r6 : List Pick := (choose 67 ma (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])]))
def w34p106r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])])))
def w34p106r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt [((Quad.plus mag (Quad.opposite mI)),[])])))

def w34p106rules : Rules := [[26, 126], [18, 134], [20, 134], [18, 38], [40, 126], [38, 46]]

private def w34p106tree : Tree :=
  .split [.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 5192297334851628803272959133322357,.leaf 5253144396830811412296309525350427,.leaf 1099511728227,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.split [.leaf 98313,.leaf 822752303755222646557536081743116628575535758297157011996184693,.leaf 1467210715214023155211994006448189748286796763163,.leaf 348789433882409074598064655502592029659163,.leaf 7829010416494573484080029285584923,.leaf 309485028556321219393196149,.leaf 18446745774516703259,.leaf 65635],.leaf 2,.leaf 4,.leaf 2],.leaf 309485037923808440028858413],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 12980742620236009671697801754611775,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 6,.leaf 6],.split [.leaf 98313,.leaf 12980742620236009671697801754611775,.leaf 10,.leaf 10,.leaf 8,.leaf 8,.leaf 10,.leaf 10],.leaf 49135639740514288006005442905689461705177377726154247195,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 5192297327598064734270741268237375,.leaf 2,.leaf 4,.leaf 2],.leaf 65581]]]

private theorem w34p106check : Rejected w34p106rules [w34p106r4,w34p106r3,w34p106r6,w34p106r1,w34p106r2] :=
  certify _ _ w34p106tree (by decide +kernel)

theorem w34p106 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p106rules)
    (h4 : D.c * (1-D.a) + (D.d * D.g + (-1)) = 0)
    (h3 : f 23 * D.g + (D.d * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h6 : f 67 * D.a + (f 63 * (1-D.a) + (D.c * D.e + (-1))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.d * (1-D.a) + (D.a * D.e + (-1))))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (D.a * D.g + (-1)))) = 0)
    : False := by
  apply w34p106check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) (by decide) h4
  · exact finish (addChoice ((D.rep_mde.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 23)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_ma (hf 67)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2

end Letac.Wide
