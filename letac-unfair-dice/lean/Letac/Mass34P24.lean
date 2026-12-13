module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P77

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p24r1 : List Pick := (choose 13 mc (choose 10 mt [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p24r3 : List Pick := (choose 26 md (choose 22 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])]))
def w34p24r5 : List Pick := (choose 48 mc (choose 45 mt (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])])))
def w34p24r6 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p24r7 : List Pick := (choose 61 md (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])])))
def w34p24r8 : List Pick := (choose 67 ma (choose 65 mg (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])])))
def w34p24r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 1 meL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))

def w34p24rules : Rules := [[103, 126], [44, 134], [84, 122], [102, 127], [10, 84], [12, 102], [20, 106], [90, 122], [12, 98], [96, 114], [96, 116], [98, 122], [10, 102], [96, 130], [84, 96, 102], [20, 52], [26, 44], [26, 84, 98], [26, 102], [52, 90], [26, 114], [26, 84, 96]]

private def w34p24tree : Tree :=
  .split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 30533461606411968758814789493650627112416818068578308881658752540309610890374862877528348895039624374895205740851840292687129816885181393572875,.leaf 0,.leaf 2,.leaf 0,.leaf 2,.leaf 0],.split [.leaf 98313,.leaf 0,.leaf 464227542834480394570633737,.leaf 0,.leaf 2,.leaf 0,.leaf 2,.leaf 0],.leaf 311902879907320084411026549,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.split [.leaf 98313,.leaf 36971457121351146143510146640346059331372866684544158729,.split [.leaf 6,.split [.leaf 98311,.leaf 2262568827999607544368235052519872618037744441422106062867469323,.leaf 1649267541003,.leaf 6955666651501066080272638874854782976008557623630062303503142434739209,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 6,.leaf 1099511729269,.leaf 6,.leaf 2,.leaf 6,.leaf 2],.leaf 311902879907320084411026549,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 1099511727185,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.leaf 464227533466993736575683605,.split [.leaf 98313,.leaf 0,.leaf 36875675442132175570245537627954750050538507280106722601,.leaf 0,.leaf 2,.leaf 0,.leaf 2,.leaf 0],.leaf 24711492794423991720500363978052357380543127735773499509,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.split [.leaf 98313,.split [.leaf 6,.leaf 6901746971889524687129730824643743067178924476164409314856913005057063,.leaf 6,.leaf 4384505044362562548728383898544778905550837650549,.leaf 6,.leaf 2,.leaf 6,.leaf 2],.split [.leaf 6,.leaf 36875675442132175570245537627954750050538507280106722601,.leaf 6,.leaf 1099511727149,.leaf 6,.leaf 2,.leaf 6,.leaf 2],.split [.leaf 6,.leaf 2203670568546726301657765045881789687040986681425,.leaf 6,.leaf 464227533611108357715890189,.leaf 6,.leaf 2,.leaf 6,.leaf 2],.leaf 14,.leaf 14,.leaf 14,.leaf 14],.split [.leaf 98313,.leaf 7808728471118436401559596557208657,.leaf 85915537836551438036782510568930437205175472769198034971,.leaf 464227533466993736575683605,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.leaf 1649267508323,.split [.leaf 98313,.leaf 464227542834480411750501981,.leaf 217780722739540831103966694523034023399433,.leaf 1467210758770163524943689271262633244850389094407,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.split [.leaf 98313,.split [.leaf 6,.split [.leaf 98311,.leaf 1770012043152815348304303347665293264636779475818780270831703540180184790004474059622080678255629990705741917395037,.leaf 1649267541003,.leaf 24519930868942731328501062617895152247237839632765917277,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 6,.leaf 116244408987646435308407136337845457467824867715759818499687530648259476395089,.leaf 6,.leaf 2,.leaf 6,.leaf 2],.leaf 1649267508245,.split [.leaf 6,.leaf 12980742770142820671398473118093411,.leaf 6,.leaf 130668434211632000447415351112745028259937,.leaf 6,.leaf 2,.leaf 6,.leaf 2],.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.leaf 18,.leaf 20,.leaf 18,.leaf 22,.leaf 18,.leaf 20,.leaf 18],.split [.leaf 98313,.leaf 18,.leaf 20,.leaf 18,.split [.leaf 6,.split [.leaf 98311,.leaf 134859611272788409336788289699918550959007785438205319215,.leaf 1649267541003,.leaf 43661432373408361515667043184798534226378137311320696370210288294822593495729008816172640846673966763668933850419098389445908545,.leaf 24,.leaf 24,.leaf 24,.leaf 24,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 24,.leaf 24,.leaf 24,.leaf 24],.leaf 6,.leaf 26,.leaf 6,.leaf 2,.leaf 6,.leaf 2],.leaf 18,.leaf 20,.leaf 18],.split [.leaf 98313,.leaf 18,.leaf 20,.leaf 18,.leaf 22,.leaf 18,.leaf 20,.leaf 18],.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.leaf 620278121959646390697193512516181475371166269585706879333501999,.leaf 28,.leaf 28,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 65635,.leaf 65635],.leaf 30,.leaf 30],.split [.leaf 98313,.leaf 32,.split [.leaf 98313,.split [.leaf 98313,.leaf 34,.leaf 36,.leaf 36,.leaf 466645394041365746549852193,.leaf 34,.leaf 36,.leaf 36],.leaf 38,.leaf 38,.split [.leaf 98313,.split [.leaf 98313,.leaf 40,.leaf 20,.leaf 40,.leaf 22,.leaf 40,.leaf 20,.leaf 40],.leaf 36,.leaf 36,.split [.leaf 98313,.leaf 40,.leaf 20,.leaf 40,.leaf 464227542690365773430459473,.leaf 40,.leaf 20,.leaf 40],.leaf 65557,.leaf 36,.leaf 36],.leaf 42,.leaf 38,.leaf 38],.leaf 32],.leaf 65599]

private theorem w34p24check : Rejected w34p24rules [w34p24r1,w34p24r3,w34p24r5,w34p24r6,w34p24r7,w34p24r8,w34p24r0] :=
  certify _ _ w34p24tree (by decide +kernel)

theorem w34p24 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p24rules)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 22 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1)))) = 0)
    (h5 : f 48 * D.c + (f 45 * (1-D.c) + (f 42 * (1-D.a) + (D.d * D.g + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h7 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    (h8 : f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 1 * D.e + (D.a * (1-D.a) + (-1))))) = 0)
    : False := by
  apply w34p24check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_mt (hf 45)) D.rep_mc (hf 48)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) (by decide) h8
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0

end Letac.Wide
