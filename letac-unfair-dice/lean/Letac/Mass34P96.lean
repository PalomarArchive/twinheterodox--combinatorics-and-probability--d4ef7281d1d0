module

public import Letac.WideAtoms

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p96r4 : List Pick := [((Quad.plus mcb (Quad.plus mdg (Quad.opposite mI))),[])]
def w34p96r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p96r6 : List Pick := (choose 67 ma (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])]))
def w34p96r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])])))
def w34p96r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p96r5 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p96r7 : List Pick := (choose 75 md (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))))
def w34p96r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL (choose 1 meL [((Quad.plus mabL (Quad.opposite mIL)),[])])))))

def w34p96rules : Rules := [[45, 102], [20, 106], [20, 52], [26, 126], [18, 134], [44, 134], [126, 143], [2, 19], [10, 41], [12, 126], [46, 148], [135, 150], [40, 126]]

private def w34p96tree : Tree :=
  .split [.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 18446745757336833141,.split [.leaf 98313,.leaf 130668434171067344445088074579794951507993,.split [.leaf 98313,.leaf 27670117244435796013,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 18446745774516703349,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 1099511728227,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.split [.leaf 98313,.leaf 8,.split [.leaf 98313,.leaf 10,.split [.leaf 98313,.leaf 27670117244435796013,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 10,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 8,.split [.leaf 98313,.leaf 10,.leaf 824359254155223287018943071058379431863383654873006692855091317,.leaf 10,.leaf 824359254155223287018943071058379431863383654873006692855091227,.leaf 10,.leaf 5192297175273420902372301403754523,.leaf 10],.leaf 8,.leaf 65599,.leaf 8],.leaf 18446745748746897453],.split [.leaf 98313,.split [.leaf 98313,.leaf 309485028916609172402965621,.split [.leaf 98313,.leaf 2929180728991694819717937819905889183314412965256293334769703911336445000455759040593,.split [.leaf 98313,.split [.leaf 12,.leaf 12,.split [.leaf 98311,.leaf 14,.leaf 87792855857899452380569088891161103408393,.leaf 14,.leaf 232939325893914285681411597851530350735255788689633483859,.leaf 14,.leaf 73559787457318380547752862088895430152526209276526566409,.leaf 14,.leaf 16,.leaf 14,.leaf 16,.leaf 14,.leaf 16,.leaf 14,.leaf 16,.leaf 14,.leaf 18,.leaf 14,.leaf 18,.leaf 14,.leaf 18,.leaf 14,.leaf 18,.leaf 14,.leaf 16,.leaf 14,.leaf 16,.leaf 14,.leaf 16,.leaf 14,.leaf 16,.leaf 14],.leaf 309485038644384440537684085,.leaf 12,.leaf 12,.leaf 20,.leaf 20,.leaf 12,.leaf 12,.leaf 22,.leaf 22,.leaf 12,.leaf 12,.leaf 22,.leaf 22],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 18446745774516703349,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 310693954087705455236320373,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.split [.leaf 98313,.leaf 8,.split [.leaf 98313,.leaf 10,.split [.leaf 98313,.leaf 1649267543049,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 10,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 8,.leaf 311902889418921960546602011,.leaf 8,.leaf 65599,.leaf 8],.leaf 65837],.split [.leaf 98313,.leaf 24,.leaf 218121025753955522215188018330079011899473,.leaf 24],.leaf 65671]]

private theorem w34p96check : Rejected w34p96rules [w34p96r4,w34p96r2,w34p96r6,w34p96r1,w34p96r3,w34p96r5,w34p96r7,w34p96r0] :=
  certify _ _ w34p96tree (by decide +kernel)

theorem w34p96 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p96rules)
    (h4 : D.c * (1-D.a) + (D.d * D.g + (-1)) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1)))) = 0)
    (h6 : f 67 * D.a + (f 63 * (1-D.a) + (D.c * D.e + (-1))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.d * (1-D.a) + (D.a * D.e + (-1))))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h5 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (f 1 * D.e + (D.a * (1-D.a) + (-1)))))) = 0)
    : False := by
  apply w34p96check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) (by decide) h4
  · exact finish (addChoice (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_ma (hf 67)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0

end Letac.Wide
