module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P79

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p135r3 : List Pick := [((Quad.plus mce (Quad.plus mdg (Quad.plus mat (Quad.opposite mI)))),[])]
def w34p135r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mdb (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p135r6 : List Pick := (choose 61 md (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])]))
def w34p135r4 : List Pick := (choose 41 mc (choose 38 mt (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])])))
def w34p135r5 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p135r7 : List Pick := (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))
def w34p135r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))

def w34p135rules : Rules := [[101, 140], [5, 34], [10, 70], [12, 98], [34, 148], [100, 141], [12, 100], [34, 106], [82, 114], [70, 122], [76, 122], [98, 122], [10, 100], [82, 142], [40, 70, 98], [40, 100], [40, 142], [76, 148], [70, 76, 106], [40, 114, 122]]

private def w34p135tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.split [.leaf 2,.leaf 290384859143077782077715533457073493515192223023492264341836989784177670002971,.leaf 2,.leaf 822752340343550784563104576952893003985076240602136069110077521,.leaf 2,.leaf 4,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2,.leaf 4],.leaf 0,.leaf 8,.leaf 0,.leaf 8,.leaf 0],.split [.leaf 10,.split [.leaf 2,.leaf 615359104724115185462287367923109383152436616416876809386887210537254382410062544889211849967550419951366681997320964138217159636935785872871045273939,.leaf 2,.leaf 463168388114964992968580743965982285347271746193283848190824845131181457578065,.leaf 2,.leaf 4,.leaf 2,.leaf 4,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 4,.leaf 2,.leaf 4],.leaf 10,.leaf 1099511728245,.leaf 10,.leaf 8,.leaf 10,.leaf 8],.leaf 1099511727149,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 36875676172882951360121259427776067747923108660317851981,.leaf 0,.leaf 8,.leaf 0,.leaf 8,.leaf 0],.split [.leaf 10,.leaf 36875676172882951360121259427776067747923108660317851981,.leaf 10,.leaf 928455076517645813748438645,.leaf 10,.leaf 8,.leaf 10,.leaf 8],.leaf 311902879907320067231156507,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.split [.leaf 98313,.leaf 2197961838772470223743119750276857163074605584393,.split [.leaf 10,.leaf 1371303758542665314477417723104442349452068665665457179819422483136288972588970614287882785789121539,.leaf 10,.leaf 928455076517645813748438645,.leaf 10,.leaf 8,.leaf 10,.leaf 8],.leaf 1099511728149,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 16,.leaf 16,.leaf 16,.leaf 16],.split [.leaf 98313,.leaf 18,.leaf 20,.leaf 18,.split [.leaf 98313,.leaf 22,.split [.leaf 10,.split [.leaf 2,.leaf 63526208804619436870936509299752590335104919187455432123220476797660513101915645372140429473623764318414306208566699625179192028309573853173820547582119778313,.leaf 2,.leaf 24519930874651723460454349543472546327007941146194319387,.leaf 2,.leaf 24,.leaf 2,.leaf 24,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 24,.leaf 2,.leaf 24],.leaf 10,.leaf 26,.leaf 10,.leaf 8,.leaf 10,.leaf 8],.leaf 22,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 18,.leaf 20,.leaf 18],.split [.leaf 98313,.leaf 18,.leaf 20,.leaf 18,.leaf 16,.leaf 18,.leaf 20,.leaf 18]],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 28,.leaf 30,.leaf 30,.split [.leaf 98313,.leaf 0,.leaf 32,.leaf 0,.leaf 55151478634617623921735332283491212902419235588329636630369488450210654426454284138204570942515430023042075,.leaf 0,.leaf 32,.leaf 0],.leaf 28,.leaf 30,.leaf 30],.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 32,.leaf 0,.leaf 34,.leaf 0,.leaf 32,.leaf 0],.leaf 30,.leaf 30,.split [.leaf 98313,.leaf 0,.leaf 32,.leaf 0,.leaf 34,.leaf 0,.leaf 32,.leaf 0],.leaf 65557,.leaf 30,.leaf 30],.split [.leaf 98313,.leaf 28,.leaf 30,.leaf 30,.leaf 36,.leaf 28,.leaf 30,.leaf 30],.leaf 16,.leaf 16,.leaf 16,.leaf 16],.split [.leaf 98313,.leaf 18,.leaf 20,.leaf 18,.split [.leaf 98313,.leaf 22,.leaf 30,.leaf 30,.split [.leaf 98313,.leaf 0,.leaf 32,.leaf 0,.leaf 81608756715904036807565627095951773455038972137698088909960204272868371205997541888339580169,.leaf 0,.leaf 32,.leaf 0],.leaf 22,.leaf 30,.leaf 30],.leaf 18,.leaf 20,.leaf 18],.leaf 38],.leaf 65635]]

private theorem w34p135check : Rejected w34p135rules [w34p135r3,w34p135r2,w34p135r6,w34p135r4,w34p135r5,w34p135r7,w34p135r0] :=
  certify _ _ w34p135tree (by decide +kernel)

theorem w34p135 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p135rules)
    (h3 : D.c * D.e + (D.d * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.g + (-1)))) = 0)
    (h6 : f 61 * D.d + (f 57 * D.e + (D.c * (1-D.a) + (-1))) = 0)
    (h4 : f 41 * D.c + (f 38 * (1-D.c) + (f 35 * (1-D.a) + (D.d * D.e + (-1)))) = 0)
    (h5 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h7 : f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (D.a * (1-D.a) + (-1))))) = 0)
    : False := by
  apply w34p135check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mce.add (D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg))).init (f := literal f)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_md (hf 61)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mt (hf 38)) D.rep_mc (hf 41)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0

end Letac.Wide
