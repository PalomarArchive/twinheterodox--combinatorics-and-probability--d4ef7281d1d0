module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P57

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p131r1 : List Pick := (choose 12 md (choose 9 mg [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p131r6 : List Pick := (choose 46 ma (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])]))
def w34p131r7 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p131r2 : List Pick := (choose 20 mc (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])])))
def w34p131r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p131r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p131r5 : List Pick := (choose 39 ma (choose 38 mt (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])])))
def w34p131r8 : List Pick := (choose 82 mdH (choose 81 maH (choose 77 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])])))

def w34p131rules : Rules := [[18, 35], [18, 59], [44, 78], [68, 84], [31, 46], [52, 70], [52, 76], [18, 162], [18, 164], [52, 62], [18, 44, 52], [30, 47], [30, 68], [25, 40], [18, 106], [18, 92], [24, 84], [24, 98], [24, 41], [19, 34], [44, 92], [30, 92], [18, 24]]

private def w34p131tree : Tree :=
  .split [.leaf 98313,.split [.leaf 1649267508305,.split [.leaf 98313,.split [.leaf 0,.leaf 0,.split [.leaf 98313,.split [.leaf 2,.split [.leaf 98313,.leaf 3900515059312428707383599901396168358571229649797549373407113861369675445226382136917,.leaf 116696725314062818545300412942067424804824143519351580953675149441129081050709,.leaf 309485056226437329957493001,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 2,.leaf 1099511727129,.leaf 2,.leaf 6,.leaf 2,.leaf 6],.leaf 8,.leaf 8,.split [.leaf 2,.split [.leaf 98313,.leaf 10,.leaf 12,.leaf 10,.split [.leaf 98307,.leaf 1649267544079,.leaf 14,.leaf 14,.leaf 16,.leaf 16,.leaf 14,.leaf 14],.leaf 10,.leaf 12,.leaf 10],.leaf 2,.leaf 18,.leaf 2,.leaf 6,.leaf 2,.leaf 18],.leaf 20,.leaf 8,.leaf 8],.split [.leaf 22,.leaf 22,.split [.leaf 2,.leaf 773712552511710292399427593,.leaf 2,.leaf 414590052198714692668700700464280123887421235665893992668696895,.leaf 2,.leaf 24,.leaf 2,.leaf 24],.leaf 310693954087705438056452101,.leaf 22,.leaf 22,.split [.leaf 2,.leaf 50492813396440345241312312265202384270481834379775080719973304907656846766093209374236528497376547347928163,.leaf 2,.leaf 18,.leaf 2,.leaf 24,.leaf 2,.leaf 24],.leaf 20],.leaf 0,.leaf 0,.leaf 26,.leaf 26],.leaf 28,.leaf 28],.leaf 30,.leaf 30],.split [.leaf 1649267508251,.leaf 32,.split [.leaf 98313,.leaf 34,.split [.leaf 36,.leaf 36,.leaf 38,.leaf 38,.split [.leaf 98313,.leaf 40,.leaf 8,.leaf 8,.leaf 86011323192360686204125493880660130135788264164749152813,.leaf 40,.leaf 8,.leaf 8],.leaf 42,.leaf 38,.leaf 38],.leaf 34],.leaf 32],.leaf 44]

private theorem w34p131check : Rejected w34p131rules [w34p131r1,w34p131r6,w34p131r7,w34p131r2,w34p131r3,w34p131r4,w34p131r5,w34p131r8] :=
  certify _ _ w34p131tree (by decide +kernel)

theorem w34p131 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p131rules)
    (h1 : f 12 * D.d + (f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h6 : f 46 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1)))) = 0)
    (h7 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h5 : f 39 * D.a + (f 38 * (1-D.c) + (f 35 * (1-D.a) + (D.d * D.e + (-1)))) = 0)
    (h8 : f 82 * D.d + (f 81 * D.a + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1)))) = 0)
    : False := by
  apply w34p131check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_md (hf 12)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) D.rep_ma (hf 46)) (by decide) h6
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mt (hf 38)) D.rep_ma (hf 39)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h8

end Letac.Wide
