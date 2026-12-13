module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P32

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p139r4 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])]
def w34p139r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mdb (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p139r3 : List Pick := (choose 26 md (choose 23 mg [((Quad.plus mce (Quad.plus mat (Quad.opposite mI))),[])]))
def w34p139r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p139r7 : List Pick := (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))
def w34p139r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))
def w34p139r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))
def w34p139r5 : List Pick := (choose 48 mc (choose 46 ma (choose 45 mt (choose 43 me (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])])))))
def w34p139r8 : List Pick := (choose 82 mdH (choose 81 maH (choose 79 mgH (choose 78 meH (choose 77 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])])))))

def w34p139rules : Rules := [[101, 140], [85, 142], [98, 157], [4, 6, 11, 13, 18, 20, 25, 27, 34, 41, 46, 53, 84, 87, 91, 93, 97, 98, 101, 107, 141, 142, 149, 155, 156, 159, 163, 165], [6, 162], [6, 164], [4, 92], [18, 96], [24, 142], [11, 26], [10, 98], [12, 98], [46, 148], [100, 141], [84, 143], [99, 156], [24, 100], [10, 100], [12, 100], [34, 106], [34, 52], [40, 46], [40, 98], [40, 100]]

private def w34p139tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.split [.leaf 98311,.leaf 27670117261615666221,.leaf 27670117283090502683,.split [.leaf 98313,.leaf 464227533466993753755588873,.leaf 5212579732366012765948197336092681,.split [.leaf 2,.split [.leaf 4,.leaf 4,.leaf 6,.leaf 1099511734317,.leaf 4,.leaf 4,.leaf 18446745783106642037,.leaf 1099511734389,.leaf 4,.leaf 4,.leaf 8,.leaf 8,.leaf 4,.leaf 4,.leaf 8,.leaf 8,.leaf 4,.leaf 4,.leaf 10,.leaf 10,.leaf 4,.leaf 4,.leaf 10,.leaf 10,.leaf 4,.leaf 4,.leaf 8,.leaf 8,.leaf 4,.leaf 4,.leaf 8,.leaf 8],.leaf 2,.leaf 18446745774516706403,.leaf 2,.leaf 5212579577623517366878093160061961,.leaf 2,.leaf 1099511733293,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 14,.leaf 2,.leaf 14,.leaf 2,.leaf 14,.leaf 2,.leaf 14,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 12],.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 20,.leaf 20,.leaf 20,.leaf 20],.leaf 0,.leaf 24,.leaf 0,.leaf 24,.leaf 0],.split [.leaf 26,.split [.leaf 98311,.leaf 27670117261615666221,.leaf 305573604437230886204594218747414427636855,.split [.leaf 98313,.leaf 27670117278795536393,.leaf 5126674278429676914927106482520388757734585374747,.split [.leaf 98313,.leaf 28,.split [.leaf 98307,.leaf 1950257616274130411136238375642433648314987367997538877170038394319053809749327977473,.leaf 30,.leaf 30,.leaf 1649267510275,.leaf 10384594198222178733466304253108305,.leaf 30,.leaf 30,.leaf 8,.leaf 8,.leaf 30,.leaf 30,.leaf 8,.leaf 8,.leaf 30,.leaf 30,.leaf 10,.leaf 10,.leaf 30,.leaf 30,.leaf 10,.leaf 10,.leaf 30,.leaf 30,.leaf 8,.leaf 8,.leaf 30,.leaf 30,.leaf 8,.leaf 8,.leaf 30,.leaf 30],.leaf 28,.leaf 1649267509329,.leaf 28,.leaf 412983175454277342737792316942564279623560508244211377409072173,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 14,.leaf 28,.leaf 14,.leaf 28,.leaf 14,.leaf 28,.leaf 14,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28],.leaf 32,.leaf 32,.leaf 32,.leaf 32,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 34,.leaf 34,.leaf 34,.leaf 34,.leaf 36,.leaf 36,.leaf 36,.leaf 36,.leaf 34,.leaf 34,.leaf 34,.leaf 34],.leaf 26,.leaf 1099511730293,.leaf 26,.leaf 24,.leaf 26,.leaf 24],.leaf 1099511729197,.leaf 38,.leaf 38,.leaf 38,.leaf 38],.leaf 40,.leaf 40],.split [.leaf 98313,.leaf 42,.split [.leaf 98313,.leaf 44,.leaf 46,.leaf 44,.leaf 464227533466993758050618395,.leaf 44,.leaf 46,.leaf 44],.leaf 42],.leaf 1099511727203]]

private theorem w34p139check : Rejected w34p139rules [w34p139r4,w34p139r2,w34p139r3,w34p139r6,w34p139r7,w34p139r0,w34p139r1,w34p139r5,w34p139r8] :=
  certify _ _ w34p139tree (by decide +kernel)

theorem w34p139 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p139rules)
    (h4 : D.c * (1-D.a) + (D.d * D.e + (-1)) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.g + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (D.c * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h7 : f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (D.a * (1-D.a) + (-1))))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    (h5 : f 48 * D.c + (f 46 * D.a + (f 45 * (1-D.c) + (f 43 * D.e + (f 42 * (1-D.a) + (D.d * D.g + (-1)))))) = 0)
    (h8 : f 82 * D.d + (f 81 * D.a + (f 79 * D.g + (f 78 * D.e + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1)))))) = 0)
    : False := by
  apply w34p139check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) (by decide) h4
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_me (hf 43)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) D.rep_mc (hf 48)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_meH (hf 78)) D.rep_mgH (hf 79)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h8

end Letac.Wide
