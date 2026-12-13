module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P129

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p116r2 : List Pick := (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])])
def w34p116r3 : List Pick := (choose 22 me [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])])
def w34p116r1 : List Pick := (choose 12 md (choose 9 mg [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p116r6 : List Pick := (choose 68 md (choose 67 ma (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])])))
def w34p116r7 : List Pick := (choose 75 md (choose 74 ma (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))
def w34p116r8 : List Pick := (choose 82 mdH (choose 81 maH (choose 77 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])])))
def w34p116r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])]))))
def w34p116r5 : List Pick := (choose 53 ma (choose 51 mg (choose 50 me (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])]))))

def w34p116rules : Rules := [[18, 35], [134, 151], [149, 164], [24, 134, 140], [24, 126, 136], [24, 44], [19, 34], [34, 162], [34, 148], [135, 150], [44, 103], [34, 106], [68, 126], [44, 134], [44, 136]]

private def w34p116tree : Tree :=
  .split [.split [.split [.leaf 98313,.leaf 0,.split [.leaf 98313,.leaf 464227533466993736575716379,.split [.leaf 2,.leaf 2,.leaf 2,.leaf 2,.split [.leaf 98307,.leaf 464227534043454523238880283,.leaf 5835595345995733658720344610344574756382942040518314028572518284778479075805555233311,.leaf 73559787463027370297716599825282135071917721379215086619,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 6,.leaf 18446745783106637851,.leaf 6],.leaf 1099511729709,.leaf 131689283786848789901150889880296362183707,.leaf 8,.leaf 18446745783106636827,.leaf 8],.leaf 0],.split [.leaf 98313,.leaf 0,.leaf 10,.leaf 0]],.split [.split [.leaf 12,.split [.leaf 98313,.leaf 3659463214766515306101407431878001244016216182353,.split [.leaf 2,.leaf 2,.leaf 2,.leaf 2,.split [.leaf 98307,.leaf 1083197581068033693635908689,.leaf 14,.leaf 14,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.split [.leaf 98307,.leaf 1083197553109683916975083547,.leaf 14,.leaf 14,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 16,.leaf 16],.leaf 65581,.split [.leaf 98313,.leaf 27670117244435795061,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.split [.leaf 98313,.leaf 27670117227255925823,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 18446745765926766655,.leaf 65599],.leaf 12,.leaf 7808728006890921741599570328094783],.split [.leaf 12,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98307,.split [.leaf 98313,.split [.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 131689281352959645925440976142377934722569,.leaf 1099511729245,.leaf 27660906516232108623924786795275998071815846938332399125332896820534353,.leaf 1099511727185,.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 22,.leaf 22,.leaf 22,.leaf 22],.split [.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 540503007104889160960483960965489454519903544497205192618131280578271419175661882045457293526353148815768146746891,.leaf 1099511729245,.leaf 1478628783867954190154682441343527936006664919157,.leaf 1099511727149,.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 22,.leaf 22,.leaf 22,.leaf 22],.leaf 87792855857899765492337922336571923732507,.split [.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 820219071573701045517342847877941740337705272245850388862836941608527084878961749211908809378864431,.leaf 618970047601038307792882787,.leaf 87792855857899451171624822533003679997557,.leaf 1099511730311,.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 22,.leaf 22,.leaf 22,.leaf 22],.leaf 1472919706325124088230665037558570061243749668891,.leaf 5212579577623517150705276686538851,.leaf 5212579887108527476453555216423541,.leaf 24,.leaf 24,.leaf 24,.leaf 24,.leaf 24,.leaf 24,.leaf 24,.leaf 24],.leaf 14,.leaf 14,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 26,.leaf 26,.leaf 28,.leaf 28,.leaf 26,.leaf 26],.leaf 12,.leaf 10]]]

private theorem w34p116check : Rejected w34p116rules [w34p116r2,w34p116r3,w34p116r1,w34p116r6,w34p116r7,w34p116r8,w34p116r4,w34p116r5] :=
  certify _ _ w34p116tree (by decide +kernel)

theorem w34p116 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p116rules)
    (h2 : f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1))) = 0)
    (h3 : f 22 * D.e + (D.d * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h1 : f 12 * D.d + (f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h6 : f 68 * D.d + (f 67 * D.a + (f 63 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h8 : f 82 * D.d + (f 81 * D.a + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (f 29 * D.e + (D.d * (1-D.a) + (-1))))) = 0)
    (h5 : f 53 * D.a + (f 51 * D.g + (f 50 * D.e + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1))))) = 0)
    : False := by
  apply w34p116check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) (by decide) h2
  · exact finish (addChoice ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_md (hf 12)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h8
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h5

end Letac.Wide
