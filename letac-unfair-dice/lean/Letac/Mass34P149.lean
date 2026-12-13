module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P42

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p149r2 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.plus mag (Quad.opposite mI)))),[])]
def w34p149r3 : List Pick := (choose 26 md (choose 23 mg [((Quad.plus mat (Quad.opposite mI)),[])]))
def w34p149r6 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p149r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p149r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p149r5 : List Pick := (choose 46 ma (choose 45 mt (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])])))
def w34p149r7 : List Pick := (choose 75 md (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))))

def w34p149rules : Rules := [[21, 60], [85, 142], [18, 148], [107, 150], [18, 92], [68, 98], [20, 61], [20, 148], [46, 92], [26, 98], [18, 106], [20, 106], [26, 46, 68], [52, 62], [52, 84], [52, 90], [18, 20, 52], [46, 52, 106]]

private def w34p149tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.split [.leaf 98313,.leaf 24807273765728155371985049767622973757776571762680599089,.split [.leaf 98313,.leaf 2738335461659371212210139782200291190682632650097310989957434483759521792637863458672548024466642989,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2,.leaf 6,.leaf 6,.leaf 2,.leaf 2,.leaf 6,.leaf 6,.leaf 2,.leaf 2],.leaf 1099511727203,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 0,.leaf 10,.leaf 0,.leaf 10,.leaf 0],.split [.leaf 12,.split [.leaf 98313,.leaf 24807273765728155371985049767622973757776571762680599089,.split [.leaf 98313,.leaf 1649267543049,.leaf 2,.leaf 2,.leaf 14,.leaf 14,.leaf 2,.leaf 2,.leaf 6,.leaf 6,.leaf 2,.leaf 2,.leaf 6,.leaf 6,.leaf 2,.leaf 2],.leaf 131008716456858482497912176902185741783047,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 12,.leaf 1099511729177,.leaf 12,.leaf 10,.leaf 12,.leaf 10],.leaf 1099511728173,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 20,.split [.leaf 98313,.leaf 0,.leaf 1649267541001,.leaf 0,.leaf 24,.leaf 0,.leaf 24,.leaf 0],.leaf 20,.leaf 22,.leaf 20],.leaf 65599],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 26,.leaf 0,.leaf 10,.leaf 0,.leaf 26,.leaf 0],.split [.leaf 12,.split [.leaf 98313,.leaf 28,.leaf 30,.leaf 28,.split [.leaf 98313,.leaf 1649267543049,.leaf 2,.leaf 2,.leaf 14,.leaf 14,.leaf 2,.leaf 2,.leaf 6,.leaf 6,.leaf 2,.leaf 2,.leaf 6,.leaf 6,.leaf 2,.leaf 2],.leaf 28,.leaf 30,.leaf 28],.leaf 12,.leaf 26,.leaf 12,.leaf 10,.leaf 12,.leaf 26],.leaf 32,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 20,.split [.leaf 98313,.leaf 0,.leaf 26,.leaf 0,.leaf 232941137779541740782574494211535519399036019976026095315022938664300985027627,.leaf 0,.leaf 26,.leaf 0],.leaf 20,.leaf 22,.leaf 20],.leaf 65599],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 26,.leaf 0,.leaf 10,.leaf 0,.leaf 26,.leaf 0],.leaf 27670117244435795043,.leaf 32,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 34,.leaf 34]]]

private theorem w34p149check : Rejected w34p149rules [w34p149r2,w34p149r3,w34p149r6,w34p149r1,w34p149r4,w34p149r5,w34p149r7] :=
  certify _ _ w34p149tree (by decide +kernel)

theorem w34p149 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p149rules)
    (h2 : D.c * (1-D.a) + (D.d * D.e + (D.a * D.g + (-1))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h6 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (D.d * (1-D.a) + (-1)))) = 0)
    (h5 : f 46 * D.a + (f 45 * (1-D.c) + (f 42 * (1-D.a) + (D.d * D.g + (-1)))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    : False := by
  apply w34p149check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mde.add (D.rep_mag.add D.rep_mI.neg))).init (f := literal f)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7

end Letac.Wide
