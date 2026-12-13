module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P46

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p159r3 : List Pick := [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])]
def w34p159r2 : List Pick := (choose 19 md (choose 15 me [((Quad.plus mcb (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p159r6 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p159r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p159r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p159r7 : List Pick := (choose 75 md (choose 74 ma (choose 71 me (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))))
def w34p159r8 : List Pick := (choose 82 mdH (choose 81 maH (choose 78 meH (choose 77 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])]))))
def w34p159r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL (choose 1 meL [((Quad.plus mabL (Quad.opposite mIL)),[])])))))
def w34p159r5 : List Pick := (choose 41 mc (choose 39 ma (choose 38 mt (choose 37 mg (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])])))))

def w34p159rules : Rules := [[21, 60], [5, 62], [18, 77], [3, 4, 7, 11, 13, 18, 21, 27, 30, 39, 61, 62, 69, 71, 75, 76, 79, 83, 98, 107, 140, 142, 149, 151, 154, 156, 163, 165], [30, 78], [30, 82], [10, 98], [12, 98], [62, 162], [149, 164], [18, 148], [18, 150], [68, 98], [20, 61], [4, 63], [20, 162], [20, 148], [20, 150], [26, 30], [30, 106], [38, 98], [18, 38], [20, 38]]

private def w34p159tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.split [.leaf 98313,.leaf 2197961579477309185571014979432870901387618260275,.leaf 27670117278795535369,.split [.leaf 98307,.leaf 2197961838772480567771867705846452597413097150551,.leaf 464227533466993736575720023,.split [.leaf 2,.leaf 2,.split [.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 6,.leaf 5232861987227169037302040411349001,.leaf 18446745808876445759,.leaf 1099511734335,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 309485038428211619769196077,.leaf 2,.leaf 2,.leaf 309485038356154085860809809,.leaf 1099511733365,.leaf 2,.leaf 2,.leaf 12,.leaf 12,.leaf 2,.leaf 2,.leaf 12,.leaf 12,.leaf 2,.leaf 2,.leaf 14,.leaf 14,.leaf 2,.leaf 2,.leaf 14,.leaf 14,.leaf 2,.leaf 2,.leaf 12,.leaf 12,.leaf 2,.leaf 2,.leaf 12,.leaf 12],.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 20,.leaf 20,.leaf 20,.leaf 20],.leaf 0,.leaf 24,.leaf 0,.leaf 24,.leaf 0],.split [.leaf 26,.split [.leaf 98313,.leaf 1472919836993576351207830496035470412526993576987,.leaf 27670117278795535369,.split [.leaf 98307,.leaf 131008729437600627626056005074627003062359,.leaf 27670117295975405649,.split [.leaf 98311,.leaf 27670117227255930375,.leaf 28,.leaf 28,.leaf 1957846166634386922679984663855659233158983940717993236889560310843685258558991079425,.leaf 10384594187341846356934637385784365,.leaf 28,.leaf 28,.leaf 12,.leaf 12,.leaf 28,.leaf 28,.leaf 12,.leaf 12,.leaf 28,.leaf 28,.leaf 14,.leaf 14,.leaf 28,.leaf 28,.leaf 14,.leaf 14,.leaf 28,.leaf 28,.leaf 12,.leaf 12,.leaf 28,.leaf 28,.leaf 12,.leaf 12,.leaf 28,.leaf 28],.leaf 30,.leaf 30,.leaf 30,.leaf 30,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 32,.leaf 32,.leaf 32,.leaf 32,.leaf 34,.leaf 34,.leaf 34,.leaf 34,.leaf 32,.leaf 32,.leaf 32,.leaf 32],.leaf 26,.leaf 1099511730257,.leaf 26,.leaf 24,.leaf 26,.leaf 24],.leaf 618970047673095927600680053,.leaf 36,.leaf 36,.leaf 36,.leaf 36],.leaf 38,.leaf 38],.split [.leaf 98313,.leaf 40,.split [.leaf 98313,.leaf 42,.leaf 44,.leaf 42,.leaf 2203670568206436247703584380584117521014960851995,.leaf 42,.leaf 44,.leaf 42],.leaf 40],.split [.leaf 98313,.leaf 40,.leaf 38,.leaf 38]]]

private theorem w34p159check : Rejected w34p159rules [w34p159r3,w34p159r2,w34p159r6,w34p159r1,w34p159r4,w34p159r7,w34p159r8,w34p159r0,w34p159r5] :=
  certify _ _ w34p159tree (by decide +kernel)

theorem w34p159 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p159rules)
    (h3 : D.d * D.g + (D.a * (1-D.c) + (-1)) = 0)
    (h2 : f 19 * D.d + (f 15 * D.e + (D.c * (1-D.a) + (D.a * D.g + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (D.d * (1-D.a) + (-1)))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 71 * D.e + (f 70 * (1-D.a) + (D.c * D.g + (-1))))) = 0)
    (h8 : f 82 * D.d + (f 81 * D.a + (f 78 * D.e + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1))))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (f 1 * D.e + (D.a * (1-D.a) + (-1)))))) = 0)
    (h5 : f 41 * D.c + (f 39 * D.a + (f 38 * (1-D.c) + (f 37 * D.g + (f 35 * (1-D.a) + (D.d * D.e + (-1)))))) = 0)
    : False := by
  apply w34p159check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 15)) D.rep_md (hf 19)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_me (hf 71)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_meH (hf 78)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h8
  · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mg (hf 37)) D.rep_mt (hf 38)) D.rep_ma (hf 39)) D.rep_mc (hf 41)) (by decide) h5

end Letac.Wide
