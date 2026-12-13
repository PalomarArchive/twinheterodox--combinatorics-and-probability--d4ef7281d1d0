module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis25P20

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p64r2 : List Pick := [((Quad.plus mce (Quad.plus mag (Quad.opposite mI))),[])]
def w34p64r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p64r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p64r7 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p64r8 : List Pick := (choose 61 md (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])])))
def w34p64r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))
def w34p64r5 : List Pick := (choose 41 mc (choose 39 ma (choose 38 mt (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])]))))

def w34p64rules : Rules := [[24, 58], [26, 114], [98, 122], [58, 106, 116], [44, 68], [46, 78], [46, 82], [46, 106], [46, 68], [52, 58, 116], [52, 62], [68, 98]]

private def w34p64tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 1472919706325124209924972752667248620203413771273,.leaf 27670117777011707913,.leaf 309485028700436424648922193,.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 36971456384891338068361760114272848517995823180705532931,.leaf 10379580495293370411785580225190542574846995790368233828347517077722121,.leaf 131348998823779574494927260681281478955029,.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 24807273029268389151570451512624340207113314666719384585,.leaf 1099511796745,.leaf 1099511731209,.leaf 65653,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 1099511730293,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 310693954520051002284018697,.leaf 311902879907320067231157275,.split [.leaf 98313,.leaf 414590040034531342754655442210615614594704474459736336289206293,.leaf 6,.leaf 6,.leaf 131348998925191476233161583546608247738375,.leaf 309485028556321202213326875,.leaf 6,.leaf 6],.leaf 65635,.leaf 1099511729215,.leaf 65671],.leaf 1649267542025,.leaf 1099511727129,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 1478628696755665844787702631577981362090851537929,.split [.leaf 98313,.leaf 1694858739955834116045665612830259707952132777502585385324081212472994985820654057588295673148335863363011398998299,.leaf 310693963311077492091064345,.leaf 465436458998377444137865223,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 5212579577623517943338866938319881,.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 1478628696755665702810683081362728720786453074953,.leaf 27670117777011707913,.leaf 5212579577623517943338866938319881,.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 3908103609672702715932331435851487530151142936952110783303734557415921539862334116871,.leaf 1099511796745,.leaf 1099511731209,.leaf 65653,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 1099511730293,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 5192297327598064734270719793400841,.leaf 311902879907320067231157275,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 1649267542025,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 175045120767870470049544163262145898645030433092551273986913365948017798583359,.leaf 18173039783420199183346547252368411,.leaf 5212579577623517943338866938319881,.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 311902881132299217415541767,.leaf 464227534043453994957902909,.leaf 5212579577623517943338866938319881,.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 32974523767429494485545290395854751226882024310761216408538224214475620026107706282850161725,.leaf 1099511796745,.leaf 1099511731209,.leaf 65653,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 1099511730293,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 1461501726484890921064964793760506028188896496719,.leaf 87112291245752033075533771360650569813053,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 1099511727221,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 464227533755223584446450689,.leaf 18,.leaf 18,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 88133138245102646914086019660285663677449,.leaf 311902879907320067231157275,.leaf 88133138224820238519351089594118808177691,.leaf 65635,.leaf 1099511729215,.leaf 65671],.leaf 20,.leaf 20,.split [.leaf 98313,.leaf 22,.leaf 24807273029268389491857787624221556580262804040926333991,.leaf 22,.leaf 24615712548161703943459792026745473105479344154017500175,.leaf 22,.leaf 1099511729215,.leaf 22],.split [.leaf 98313,.leaf 22,.leaf 87112291266034442679176218413106427169831,.leaf 22,.leaf 88133148629696673468760753786147152759817,.leaf 22,.leaf 1099511729215,.leaf 22],.leaf 20,.leaf 20],.split [.leaf 98313,.leaf 1649267508251,.leaf 20,.leaf 20,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 18455497226629859740316977905617850996252534013754081644865806495833516228832682027670521024814107580469277,.leaf 18,.leaf 18,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 310693954520051002284018697,.leaf 261336863109272834644865644153745187179655,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 20,.leaf 20,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 1099511727239]]

private theorem w34p64check : Rejected w34p64rules [w34p64r2,w34p64r3,w34p64r4,w34p64r7,w34p64r8,w34p64r1,w34p64r5] :=
  certify _ _ w34p64tree (by decide +kernel)

theorem w34p64 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p64rules)
    (h2 : D.c * D.e + (D.a * D.g + (-1)) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h7 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1))))) = 0)
    (h8 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    (h5 : f 41 * D.c + (f 39 * D.a + (f 38 * (1-D.c) + (f 35 * (1-D.a) + (D.d * D.e + (-1))))) = 0)
    : False := by
  apply w34p64check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h8
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mt (hf 38)) D.rep_ma (hf 39)) D.rep_mc (hf 41)) (by decide) h5

end Letac.Wide
