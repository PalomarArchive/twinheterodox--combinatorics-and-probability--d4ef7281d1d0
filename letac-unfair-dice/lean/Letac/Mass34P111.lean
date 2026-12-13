module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P157

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p111r3 : List Pick := (choose 23 mg [((Quad.plus mce (Quad.plus mat (Quad.opposite mI))),[])])
def w34p111r4 : List Pick := (choose 37 mg [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])])
def w34p111r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])])))
def w34p111r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt [((Quad.plus mag (Quad.opposite mI)),[])])))
def w34p111r6 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p111r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))
def w34p111r5 : List Pick := (choose 48 mc (choose 46 ma (choose 45 mt (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])]))))
def w34p111r7 : List Pick := (choose 75 md (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))))

def w34p111rules : Rules := [[18, 38], [40, 46], [38, 46], [84, 143], [18, 148], [93, 150], [85, 142], [18, 92], [39, 96], [10, 27], [12, 98], [34, 106], [20, 106], [26, 46, 74]]

private def w34p111tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 61491388692499609913497120266073835540544064027868892699,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 4390214643217978672118075683137275207336767654957,.leaf 4,.leaf 4,.leaf 2,.leaf 2,.leaf 4,.leaf 4],.split [.leaf 98313,.leaf 464227533539050763677960291,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 18446745744451929135,.leaf 1099511727203,.leaf 65599,.leaf 65671],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98311,.leaf 3653754226037388264250464250419716711252555273263,.split [.leaf 98313,.split [.leaf 6,.leaf 6,.leaf 61395604855282171524964116691263024353445460808183159841,.leaf 6982626598168192583262554379209513198961338083948754348169830827399213,.leaf 6,.leaf 6,.leaf 8,.leaf 8,.leaf 6,.leaf 6,.leaf 10,.leaf 10,.leaf 6,.leaf 6,.leaf 10,.leaf 10],.split [.leaf 98313,.leaf 1649267544073,.leaf 12,.leaf 12,.leaf 8,.leaf 8,.leaf 12,.leaf 12,.leaf 10,.leaf 10,.leaf 12,.leaf 12,.leaf 10,.leaf 10,.leaf 12,.leaf 12],.leaf 1099511727201,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 1099511728209,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 24615711817410929854993247835346677872610207895262401063,.leaf 309485037779693256247939171,.leaf 22,.leaf 22,.leaf 22,.leaf 22],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.leaf 49143494879327208897445685006340918847733669139781409638053978625606335089277839022567330095,.leaf 116244412438519607096726370087344414490468255559640072122102144087009565675567,.leaf 309485037779693256247939171,.leaf 24,.leaf 24,.leaf 24,.leaf 24],.leaf 4,.leaf 4,.leaf 2,.leaf 2,.leaf 4,.leaf 4],.split [.leaf 98313,.leaf 1649267508359,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 26,.leaf 311902879907320067231156769,.leaf 26,.leaf 65671]]]

private theorem w34p111check : Rejected w34p111rules [w34p111r3,w34p111r4,w34p111r1,w34p111r2,w34p111r6,w34p111r0,w34p111r5,w34p111r7] :=
  certify _ _ w34p111tree (by decide +kernel)

theorem w34p111 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p111rules)
    (h3 : f 23 * D.g + (D.c * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h4 : f 37 * D.g + (D.c * (1-D.a) + (D.d * D.e + (-1))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.d * (1-D.a) + (D.a * D.e + (-1))))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (D.a * D.g + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (D.a * (1-D.a) + (-1))))) = 0)
    (h5 : f 48 * D.c + (f 46 * D.a + (f 45 * (1-D.c) + (f 42 * (1-D.a) + (D.d * D.g + (-1))))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    : False := by
  apply w34p111check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 23)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 37)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) D.rep_mc (hf 48)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7

end Letac.Wide
