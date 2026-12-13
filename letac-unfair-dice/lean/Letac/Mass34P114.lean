module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P30

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p114r5 : List Pick := [((Quad.plus mcb (Quad.plus mdg (Quad.opposite mI))),[])]
def w34p114r1 : List Pick := (choose 13 mc (choose 10 mt [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p114r3 : List Pick := (choose 26 md (choose 22 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])]))
def w34p114r6 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p114r7 : List Pick := (choose 67 ma (choose 65 mg (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])])))
def w34p114r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 1 meL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))
def w34p114r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])]))))
def w34p114r4 : List Pick := (choose 41 mc (choose 39 ma (choose 38 mt (choose 37 mg (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])])))))
def w34p114r8 : List Pick := (choose 82 mdH (choose 81 maH (choose 79 mgH (choose 78 meH (choose 77 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])])))))

def w34p114rules : Rules := [[103, 126], [71, 130], [98, 159], [2, 6, 11, 13, 20, 27, 30, 34, 39, 41, 44, 53, 70, 75, 77, 79, 83, 98, 103, 107, 127, 130, 135, 155, 157, 158, 163, 165], [6, 162], [6, 164], [2, 78], [30, 82], [38, 130], [11, 40], [10, 98], [12, 98], [44, 134], [102, 127], [70, 131], [99, 158], [38, 102], [10, 102], [12, 102], [20, 106], [20, 52], [26, 44], [26, 98], [26, 102]]

private def w34p114tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.split [.leaf 98311,.leaf 27670117261615666257,.leaf 27670117283090502683,.split [.leaf 98313,.leaf 131349001419927849019845747934002325592073,.leaf 5212579732366012765948197336092681,.split [.leaf 2,.split [.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 6,.leaf 309485038932614851049136209,.leaf 309485038644384427652784429,.leaf 1099511734389,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 2,.leaf 18446745774516706367,.leaf 2,.leaf 5212579577623517366878093160061961,.leaf 2,.leaf 1099511733311,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 14,.leaf 2,.leaf 14,.leaf 2,.leaf 14,.leaf 2,.leaf 14,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 12],.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 20,.leaf 20,.leaf 20,.leaf 20],.leaf 0,.leaf 24,.leaf 0,.leaf 24,.leaf 0],.split [.leaf 26,.split [.leaf 98311,.leaf 27670117261615666257,.leaf 305573604437230886204594218747414427636855,.split [.leaf 98313,.leaf 27670117278795536393,.leaf 2203670655318722159181582210699434601081414457389,.split [.leaf 98313,.leaf 28,.split [.leaf 98307,.leaf 1950257616274130411136238375642433648314987367997538877170038394319053809749327977473,.leaf 27670117261615669507,.leaf 309485038644383929436577837,.leaf 30,.leaf 30,.leaf 30,.leaf 30,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 30,.leaf 30,.leaf 30,.leaf 30,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 30,.leaf 30,.leaf 30,.leaf 30,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 30,.leaf 30,.leaf 30,.leaf 30],.leaf 28,.leaf 1649267509293,.leaf 28,.leaf 116244519415587983957599662141101027920238621195636174579312843993616300547153,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 14,.leaf 28,.leaf 14,.leaf 28,.leaf 14,.leaf 28,.leaf 14,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28],.leaf 32,.leaf 32,.leaf 32,.leaf 32,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 34,.leaf 34,.leaf 34,.leaf 34,.leaf 36,.leaf 36,.leaf 36,.leaf 36,.leaf 34,.leaf 34,.leaf 34,.leaf 34],.leaf 26,.leaf 1099511730293,.leaf 26,.leaf 24,.leaf 26,.leaf 24],.leaf 1099511729233,.leaf 38,.leaf 38,.leaf 38,.leaf 38],.leaf 40,.leaf 40],.split [.leaf 98313,.leaf 42,.split [.leaf 98313,.leaf 44,.leaf 46,.leaf 44,.leaf 464227533466993758050618395,.leaf 44,.leaf 46,.leaf 44],.leaf 42],.leaf 1099511727167]]

private theorem w34p114check : Rejected w34p114rules [w34p114r5,w34p114r1,w34p114r3,w34p114r6,w34p114r7,w34p114r0,w34p114r2,w34p114r4,w34p114r8] :=
  certify _ _ w34p114tree (by decide +kernel)

theorem w34p114 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p114rules)
    (h5 : D.c * (1-D.a) + (D.d * D.g + (-1)) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 22 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h7 : f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 1 * D.e + (D.a * (1-D.a) + (-1))))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1))))) = 0)
    (h4 : f 41 * D.c + (f 39 * D.a + (f 38 * (1-D.c) + (f 37 * D.g + (f 35 * (1-D.a) + (D.d * D.e + (-1)))))) = 0)
    (h8 : f 82 * D.d + (f 81 * D.a + (f 79 * D.g + (f 78 * D.e + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1)))))) = 0)
    : False := by
  apply w34p114check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) (by decide) h5
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mg (hf 37)) D.rep_mt (hf 38)) D.rep_ma (hf 39)) D.rep_mc (hf 41)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_meH (hf 78)) D.rep_mgH (hf 79)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h8

end Letac.Wide
