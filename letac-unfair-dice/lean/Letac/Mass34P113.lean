module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P175

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p113r3 : List Pick := (choose 22 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])])
def w34p113r4 : List Pick := (choose 37 mg [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])])
def w34p113r1 : List Pick := (choose 13 mc (choose 10 mt [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p113r5 : List Pick := (choose 48 mc (choose 45 mt (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])])))
def w34p113r6 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p113r7 : List Pick := (choose 67 ma (choose 65 mg (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])])))
def w34p113r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 1 meL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))

def w34p113rules : Rules := [[44, 85], [103, 126], [44, 134], [20, 106], [102, 127], [3, 90], [10, 27], [12, 98], [26, 44], [2, 91], [12, 102], [74, 96]]

private def w34p113tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 98313,.split [.leaf 0,.split [.leaf 98313,.split [.leaf 98313,.leaf 2,.leaf 36779895230123786139743444578292183185476077253833069613,.leaf 2,.leaf 4,.leaf 2,.leaf 4,.leaf 2],.leaf 304893011226884695064237538388266658697261,.leaf 1099511727185,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 0,.split [.leaf 98313,.leaf 1649267508323,.leaf 27670117227255925769,.split [.leaf 8,.split [.leaf 10,.leaf 498214088315192427749862960422756899975593926033087922819731883712863921952026143179598770629819457581377428762447094832698038371,.leaf 10,.leaf 620278134123829820537068047857532529627333976726593243275434023,.leaf 10,.leaf 12,.leaf 10,.leaf 12,.leaf 10,.leaf 14,.leaf 10,.leaf 14,.leaf 10,.leaf 12,.leaf 10,.leaf 12],.leaf 8,.leaf 2923003406691369657700000863669953698482131932789,.leaf 8,.leaf 4,.leaf 8,.leaf 4],.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 0,.leaf 618970038377667370449702243,.leaf 0,.leaf 65635],.leaf 16,.leaf 16],.split [.leaf 98313,.split [.leaf 0,.split [.leaf 98313,.split [.leaf 98313,.leaf 2,.leaf 27670117802781511743,.leaf 2,.leaf 4,.leaf 2,.leaf 4,.leaf 2],.split [.leaf 8,.split [.leaf 98311,.leaf 18,.leaf 1649267541003,.leaf 18,.leaf 12,.leaf 18,.leaf 12,.leaf 18,.leaf 20,.leaf 18,.leaf 20,.leaf 18,.leaf 12,.leaf 18,.leaf 12,.leaf 18],.leaf 8,.leaf 1099511728245,.leaf 8,.leaf 4,.leaf 8,.leaf 4],.leaf 1099511727185,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 0,.split [.leaf 98313,.leaf 1649267508323,.leaf 36971457115642157074100697304420128584560087679570612269,.split [.leaf 8,.split [.leaf 10,.leaf 108645879620489669161809578836860423578230538706186197579947745128928635824847749480864652170348487459594576144538755108343847041,.leaf 10,.leaf 926336745064228953517572532829655918171740655168513509622939970141754294311041,.leaf 10,.leaf 12,.leaf 10,.leaf 12,.leaf 10,.leaf 14,.leaf 10,.leaf 14,.leaf 10,.leaf 12,.leaf 10,.leaf 12],.leaf 8,.split [.leaf 10,.leaf 539901798551686618407091379352463033835239457378149337783790320601049251310392389133491759522772839851647700113507,.leaf 10,.leaf 87112293902747540038175577414726597056591,.leaf 10,.leaf 12,.leaf 10,.leaf 12,.leaf 10,.leaf 14,.leaf 10,.leaf 14,.leaf 10,.leaf 12,.leaf 10,.leaf 12],.leaf 8,.leaf 4,.leaf 8,.leaf 4],.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 0,.leaf 22,.leaf 0,.leaf 22],.leaf 16,.leaf 16]]]

private theorem w34p113check : Rejected w34p113rules [w34p113r3,w34p113r4,w34p113r1,w34p113r5,w34p113r6,w34p113r7,w34p113r0] :=
  certify _ _ w34p113tree (by decide +kernel)

theorem w34p113 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p113rules)
    (h3 : f 22 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h4 : f 37 * D.g + (D.c * (1-D.a) + (D.d * D.e + (-1))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h5 : f 48 * D.c + (f 45 * (1-D.c) + (f 42 * (1-D.a) + (D.d * D.g + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h7 : f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 1 * D.e + (D.a * (1-D.a) + (-1))))) = 0)
    : False := by
  apply w34p113check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 37)) (by decide) h4
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_mt (hf 45)) D.rep_mc (hf 48)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0

end Letac.Wide
