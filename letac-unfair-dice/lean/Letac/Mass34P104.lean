module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P35

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p104r2 : List Pick := [((Quad.plus mce (Quad.plus mag (Quad.opposite mI))),[])]
def w34p104r4 : List Pick := (choose 37 mg [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])])
def w34p104r3 : List Pick := (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])]))
def w34p104r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])])))
def w34p104r5 : List Pick := (choose 46 ma (choose 45 mt (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])])))
def w34p104r6 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p104r7 : List Pick := (choose 75 md (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))))

def w34p104rules : Rules := [[84, 143], [18, 148], [93, 150], [90, 106], [18, 92], [20, 106], [92, 102], [20, 90, 92], [46, 92], [74, 148], [74, 92], [26, 84], [26, 98], [74, 106], [85, 142], [46, 148]]

private def w34p104tree : Tree :=
  .split [.split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267545097,.leaf 7788445609376528555551243003663387,.leaf 1099511727185,.leaf 217780722698976171474862967953062709335121,.leaf 309485038356153484565385243,.leaf 38013525213665504579657688854683264509525724591043064490627702209221659,.leaf 65635],.leaf 464227533466993753755586587,.split [.leaf 98313,.leaf 7788445603331908897022920393593865,.leaf 27670117227255926793,.split [.leaf 0,.leaf 0,.leaf 416196977983009361726079350650550332998688923233730510280955931,.leaf 18446745808876443693,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0,.leaf 4,.leaf 4,.leaf 0,.leaf 0,.leaf 4,.leaf 4],.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 8,.leaf 8,.leaf 8,.leaf 8],.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267545097,.split [.leaf 0,.leaf 0,.leaf 87792855999876318397177292128580404353069,.leaf 18446745808876443693,.leaf 0,.leaf 0,.leaf 309485037779693290607777801,.leaf 65653,.leaf 0,.leaf 0,.leaf 4,.leaf 4,.leaf 0,.leaf 0,.leaf 4,.leaf 4],.leaf 1099511727185,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 310693963311076925155411993,.split [.leaf 98313,.leaf 18173039319192657141501344956453897,.leaf 27670117227255926793,.split [.leaf 0,.leaf 0,.leaf 310693955672972575610345511,.leaf 18446745808876443693,.leaf 0,.leaf 0,.leaf 18446745791696640009,.leaf 65653,.leaf 0,.leaf 0,.leaf 4,.leaf 4,.leaf 0,.leaf 0,.leaf 4,.leaf 4],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.leaf 1649267545097,.leaf 12,.leaf 12,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 65635,.leaf 14,.leaf 14],.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267545097,.leaf 464227533755224147087168521,.leaf 1099511727185,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 27670117227255926811,.split [.leaf 98313,.leaf 18173039319192657141501344956453897,.leaf 217780720102827742207449153687814544725001,.split [.leaf 0,.leaf 0,.leaf 87792855959311506443428941026059282978843,.leaf 18446745224760957063,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0,.leaf 4,.leaf 4,.leaf 0,.leaf 0,.leaf 4,.leaf 4],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 18446745757336833051,.leaf 1099511729251,.leaf 65599,.leaf 65671],.split [.leaf 98313,.leaf 309485037779693239068101659,.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267545097,.leaf 55043968439151735066409643787481632639667107975448869681668783372503132767739040737757171943191776344544283,.leaf 18446745774516703259,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.leaf 1649267545097,.leaf 24711492063673221715427536829699134748027222445418188821,.leaf 18446745774516703259,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 18446745757336833033,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 310693954087705438056450147,.leaf 18446745757336833051,.leaf 1099511729251,.leaf 65599,.leaf 65671],.leaf 1099511728245],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117261615665215,.leaf 1443030437400145315559372138201990478646990854814371762781392923,.leaf 620278109699682063770081965082176680070094917606365339920338971,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.split [.leaf 98313,.leaf 27670117261615665215,.leaf 310693963311076925155411993,.split [.leaf 98313,.leaf 1649267545097,.leaf 13830453668688651730815634576079951736992522379088598865008324849569853,.split [.leaf 0,.leaf 0,.leaf 2921592004490950247058028401927666483898359350045812889803673234538617852887595849749,.leaf 17281326636395864150944211264066326720722236046093473885623929494738969,.leaf 0,.leaf 0,.leaf 18,.leaf 18,.leaf 0,.leaf 0,.leaf 4,.leaf 4,.leaf 0,.leaf 0,.leaf 4,.leaf 4],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 20,.leaf 20,.leaf 20,.leaf 20],.split [.leaf 98313,.leaf 773712543360395866762547227,.leaf 27670117227255926811,.leaf 10406540853336671971378514863545524015990890989518568558308468523044891,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.split [.leaf 98313,.leaf 22,.split [.leaf 98313,.leaf 24,.leaf 5212579584877071996334916530967579,.leaf 24,.leaf 26,.leaf 24,.leaf 26,.leaf 24],.leaf 22,.leaf 20,.leaf 22,.leaf 20,.leaf 22],.leaf 1099511729251,.leaf 65599,.leaf 65671],.split [.leaf 98313,.leaf 309485028628378779071384601,.split [.leaf 98313,.leaf 27670117261615665215,.split [.leaf 98313,.leaf 1649267545097,.leaf 49270810599182447312486509471208689985154147010621856957324277311194948163161636953447961609,.split [.leaf 98313,.leaf 130668439363364199353147899984047788627995,.leaf 28,.leaf 28,.leaf 30,.leaf 30,.leaf 28,.leaf 28,.leaf 4,.leaf 4,.leaf 28,.leaf 28,.leaf 4,.leaf 4,.leaf 28,.leaf 28],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.split [.leaf 98313,.leaf 1649267545097,.leaf 13796830072472454283145075948807027432338685072589258586468495407350699257283303536100403831990192743552009,.split [.leaf 0,.leaf 0,.leaf 621885047839721300307917148738233955966974110243746776296364111,.leaf 411376176972224740230792752806971366249306399499233671050860641,.leaf 0,.leaf 0,.leaf 30,.leaf 30,.leaf 0,.leaf 0,.leaf 4,.leaf 4,.leaf 0,.leaf 0,.leaf 4,.leaf 4],.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 1099511727167,.leaf 3900515059312432158256157839382207829352425782173486730031332077267752210917413391457,.leaf 1099511729251,.leaf 65599,.leaf 65671],.leaf 1099511728245]]]

private theorem w34p104check : Rejected w34p104rules [w34p104r2,w34p104r4,w34p104r3,w34p104r1,w34p104r5,w34p104r6,w34p104r7] :=
  certify _ _ w34p104tree (by decide +kernel)

theorem w34p104 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p104rules)
    (h2 : D.c * D.e + (D.a * D.g + (-1)) = 0)
    (h4 : f 37 * D.g + (D.c * (1-D.a) + (D.d * D.e + (-1))) = 0)
    (h3 : f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.d * (1-D.a) + (D.a * D.e + (-1))))) = 0)
    (h5 : f 46 * D.a + (f 45 * (1-D.c) + (f 42 * (1-D.a) + (D.d * D.g + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    : False := by
  apply w34p104check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) (by decide) h2
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 37)) (by decide) h4
  · exact finish (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7

end Letac.Wide
