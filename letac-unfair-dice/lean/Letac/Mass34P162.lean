module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P75

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p162r2 : List Pick := [((Quad.plus mce (Quad.plus mag (Quad.opposite mI))),[])]
def w34p162r3 : List Pick := (choose 22 me [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])])
def w34p162r7 : List Pick := (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])]))
def w34p162r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p162r5 : List Pick := (choose 41 mc (choose 38 mt (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])])))
def w34p162r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p162r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))

def w34p162rules : Rules := [[68, 70], [68, 98], [76, 106], [82, 114], [19, 76], [24, 83], [58, 82], [26, 100], [62, 106], [58, 68, 116], [18, 77], [26, 44], [44, 82], [44, 68]]

private def w34p162tree : Tree :=
  .split [.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 131689281231265173796420541761807911585817,.leaf 1649267543049,.leaf 18446745740156962843,.split [.leaf 98313,.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 174224579733096202894056000931924778587181,.leaf 2,.leaf 4,.leaf 2,.leaf 4,.leaf 2],.leaf 0,.leaf 6,.leaf 0,.leaf 6,.leaf 0],.leaf 18446745740156963867,.leaf 309485037779692693607254043,.leaf 65599],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 309485028700436373109312533,.leaf 309485038067923649579553801,.leaf 5232861987227169037302049001279611,.leaf 18446745791696573467,.leaf 65635,.leaf 174905147002239425348548842039555416757311,.leaf 65671],.split [.leaf 98313,.split [.leaf 8,.leaf 87452573572108009678447234709730296436817,.leaf 8,.leaf 10384594190968605801381643220588625,.leaf 8,.leaf 10,.leaf 8,.leaf 10,.leaf 8,.leaf 309485038356154042911201289,.leaf 8,.leaf 65653,.leaf 8,.leaf 10,.leaf 8,.leaf 10],.leaf 309485038067923649579553801,.leaf 5232861987227169037302049001279611,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 18446745740156963849,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 1649267543049,.split [.leaf 98313,.leaf 27670117227255925805,.leaf 1649267508269,.split [.leaf 98313,.split [.leaf 8,.leaf 311902881420529610747123791,.leaf 8,.leaf 18446745808876443729,.leaf 8,.leaf 10,.leaf 8,.leaf 10,.leaf 8,.leaf 18446745817466443785,.leaf 8,.leaf 65653,.leaf 8,.leaf 10,.leaf 8,.leaf 10],.split [.leaf 8,.leaf 117149041586559520563775456184997307695529765341327769132330360421978363762715,.leaf 8,.leaf 18446745808876443729,.leaf 8,.leaf 10,.leaf 8,.leaf 10,.leaf 8,.leaf 14,.leaf 8,.leaf 14,.leaf 8,.leaf 10,.leaf 8,.leaf 10],.split [.leaf 8,.leaf 87452573612672976374691489285543924242459,.leaf 8,.leaf 309485028556321253752936565,.leaf 8,.leaf 10,.leaf 8,.leaf 10,.leaf 8,.leaf 14,.leaf 8,.leaf 14,.leaf 8,.leaf 10,.leaf 8,.leaf 10],.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 27670117227255924817,.leaf 18,.leaf 309485037779692693607254043,.leaf 18],.leaf 1099511728245],.split [.leaf 98313,.split [.leaf 98313,.leaf 6955666858796073406558482076322004697425237535322827809568696693853193,.leaf 1649267543049,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 20,.leaf 130668436848345568078548956545639690377243,.leaf 20,.leaf 10,.leaf 20,.leaf 10,.leaf 20,.leaf 22,.leaf 20,.leaf 22,.leaf 20,.leaf 10,.leaf 20,.leaf 10,.leaf 20],.leaf 5192297327598064662212640424236089,.leaf 311902879907320101590897691,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 7788445602122982789177343836524643,.split [.leaf 98313,.split [.leaf 8,.leaf 175045079357390745408443890413918593301896937849935893366578505891070538324007,.leaf 8,.leaf 411376164329137236002108809647079128708409884042409083832277031,.leaf 8,.leaf 10,.leaf 8,.leaf 10,.leaf 8,.leaf 22,.leaf 8,.leaf 22,.leaf 8,.leaf 10,.leaf 8,.leaf 10],.leaf 6928707116210030442412771152524432543357907098837411821944407855567929,.leaf 309485028844551595544908863,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 24,.leaf 24,.leaf 24,.leaf 24],.leaf 26,.leaf 26,.leaf 26,.leaf 26],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 309485028700436373109312533,.leaf 49231423634821811049605287851639054319653323257749672987,.leaf 311902879907320084411028507,.leaf 5212579586085997815949545705673755,.leaf 65635,.leaf 1099511731263,.leaf 65671],.leaf 464227542978595617006260269,.split [.leaf 98313,.leaf 10433499773170399495026790971887685057043335120293554049755478749220957,.leaf 1472919706325124088230979358290693068023098741823,.leaf 311902879907320084411028507,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 24,.leaf 24,.leaf 24,.leaf 24],.leaf 1649267543049,.split [.leaf 98313,.split [.leaf 98313,.leaf 309485028700436373109312533,.leaf 24615712548161746819040579648447187077651765031994692653,.leaf 311902879907320067231159323,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 464227542978595617006260269,.split [.leaf 98313,.split [.leaf 8,.leaf 232073593033374399106403036167253673480465414907324345375119622497622490831667770758896389983468230206686534670355,.leaf 8,.leaf 36971456384891294512218834799115012542927776670025881621,.leaf 8,.leaf 10,.leaf 8,.leaf 10,.leaf 8,.leaf 22,.leaf 8,.leaf 22,.leaf 8,.leaf 10,.leaf 8,.leaf 10],.leaf 1644710116328039647098894623935021764220907416212352127481245257276555749869956349256140271949288475,.leaf 9728521851781708608332175586145465210840667746289310495645421209564695684523620471835,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 24,.leaf 24,.leaf 24,.leaf 24],.leaf 26,.leaf 26,.leaf 26,.leaf 26],.leaf 1099511728245]]]

private theorem w34p162check : Rejected w34p162rules [w34p162r2,w34p162r3,w34p162r7,w34p162r4,w34p162r5,w34p162r6,w34p162r1] :=
  certify _ _ w34p162tree (by decide +kernel)

theorem w34p162 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p162rules)
    (h2 : D.c * D.e + (D.a * D.g + (-1)) = 0)
    (h3 : f 22 * D.e + (D.d * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h7 : f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h5 : f 41 * D.c + (f 38 * (1-D.c) + (f 35 * (1-D.a) + (D.d * D.e + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1))))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    : False := by
  apply w34p162check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) (by decide) h2
  · exact finish (addChoice ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mt (hf 38)) D.rep_mc (hf 41)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1

end Letac.Wide
