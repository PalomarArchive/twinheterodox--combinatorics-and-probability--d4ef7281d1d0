module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P53

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p126r3 : List Pick := [((Quad.plus mde (Quad.plus mat (Quad.opposite mI))),[])]
def w34p126r1 : List Pick := (choose 12 md (choose 9 mg [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p126r6 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p126r2 : List Pick := (choose 20 mc (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])])))
def w34p126r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p126r7 : List Pick := (choose 68 md (choose 67 ma (choose 65 mg (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])]))))
def w34p126r8 : List Pick := (choose 82 mdH (choose 81 maH (choose 79 mgH (choose 77 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])]))))
def w34p126r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL (choose 1 meL [((Quad.plus mabL (Quad.opposite mIL)),[])])))))
def w34p126r5 : List Pick := (choose 48 mc (choose 46 ma (choose 45 mt (choose 43 me (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])])))))

def w34p126rules : Rules := [[35, 58], [3, 62], [30, 91], [2, 5, 7, 11, 13, 18, 25, 30, 35, 41, 59, 62, 69, 85, 87, 90, 93, 97, 98, 107, 126, 130, 135, 137, 154, 158, 163, 165], [18, 92], [18, 96], [10, 98], [12, 98], [62, 162], [135, 164], [30, 134], [30, 136], [68, 98], [34, 59], [2, 63], [34, 162], [34, 134], [34, 136], [18, 40], [18, 106], [24, 98], [24, 30], [24, 34]]

private def w34p126tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.split [.leaf 98313,.leaf 2197961579477309185571014979432870901387618260311,.leaf 27670117278795535369,.split [.leaf 98307,.leaf 1083197553109685033666517001,.leaf 464227533466993736575719987,.split [.leaf 2,.split [.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 6,.leaf 5232861987227169037302040411349001,.leaf 5192297342105184585651952831012873,.leaf 1099511734317,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 2,.leaf 18446745761631804533,.leaf 2,.leaf 1099511733293,.leaf 2,.leaf 1099511733365,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 14,.leaf 2,.leaf 14,.leaf 2,.leaf 14,.leaf 2,.leaf 14,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 12],.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 20,.leaf 20,.leaf 20,.leaf 20],.leaf 0,.leaf 24,.leaf 0,.leaf 24,.leaf 0],.split [.leaf 26,.split [.leaf 98313,.leaf 2197961751660184251417903989520890942206364587035,.leaf 27670117278795535369,.split [.leaf 98307,.leaf 131008729437600627626056005074627003062323,.leaf 27670117295975405613,.split [.leaf 98311,.leaf 28,.leaf 1649267509291,.leaf 28,.leaf 1957846166634386922679984663855659233158983940717993236889560310843685258558991079425,.leaf 28,.leaf 10384594187341846356934637385784401,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 14,.leaf 28,.leaf 14,.leaf 28,.leaf 14,.leaf 28,.leaf 14,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28],.leaf 30,.leaf 30,.leaf 30,.leaf 30,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 32,.leaf 32,.leaf 32,.leaf 32,.leaf 34,.leaf 34,.leaf 34,.leaf 34,.leaf 32,.leaf 32,.leaf 32,.leaf 32],.leaf 26,.leaf 1099511730221,.leaf 26,.leaf 24,.leaf 26,.leaf 24],.leaf 1099511729269,.leaf 36,.leaf 36,.leaf 36,.leaf 36],.leaf 38,.leaf 38],.split [.leaf 98313,.leaf 40,.split [.leaf 98313,.leaf 42,.leaf 44,.leaf 42,.leaf 6588175741536018374486263908134265515584411569179,.leaf 42,.leaf 44,.leaf 42],.leaf 40],.split [.leaf 98313,.leaf 40,.leaf 38,.leaf 38]]]

private theorem w34p126check : Rejected w34p126rules [w34p126r3,w34p126r1,w34p126r6,w34p126r2,w34p126r4,w34p126r7,w34p126r8,w34p126r0,w34p126r5] :=
  certify _ _ w34p126tree (by decide +kernel)

theorem w34p126 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p126rules)
    (h3 : D.d * D.e + (D.a * (1-D.c) + (-1)) = 0)
    (h1 : f 12 * D.d + (f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h7 : f 68 * D.d + (f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1))))) = 0)
    (h8 : f 82 * D.d + (f 81 * D.a + (f 79 * D.g + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1))))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (f 1 * D.e + (D.a * (1-D.a) + (-1)))))) = 0)
    (h5 : f 48 * D.c + (f 46 * D.a + (f 45 * (1-D.c) + (f 43 * D.e + (f 42 * (1-D.a) + (D.d * D.g + (-1)))))) = 0)
    : False := by
  apply w34p126check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mde.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_md (hf 12)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_mgH (hf 79)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h8
  · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_me (hf 43)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) D.rep_mc (hf 48)) (by decide) h5

end Letac.Wide
