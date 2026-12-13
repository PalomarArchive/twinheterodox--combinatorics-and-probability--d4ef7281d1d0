module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P24

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p37r1 : List Pick := (choose 12 md (choose 9 mg [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p37r7 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p37r2 : List Pick := (choose 20 mc (choose 17 mt (choose 15 me [((Quad.plus mag (Quad.opposite mI)),[])])))
def w34p37r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p37r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p37r5 : List Pick := (choose 39 ma (choose 38 mt (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])])))
def w34p37r8 : List Pick := (choose 68 md (choose 67 ma (choose 65 mg (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])]))))

def w34p37rules : Rules := [[35, 58], [30, 78], [46, 68], [52, 62], [68, 98], [34, 59], [34, 134], [34, 136], [44, 78], [46, 78], [52, 70], [52, 76], [34, 44, 52], [18, 40], [18, 106], [24, 98], [24, 30, 44], [46, 106], [24, 34], [24, 44, 52]]

private def w34p37tree : Tree :=
  .split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 465436458998377972418809097,.split [.leaf 98313,.leaf 0,.split [.leaf 98313,.leaf 464227533466993736575685657,.leaf 24483929847711906627187356439619339134590870061864384395008010980572237080263101466167407890372888064051232532980367420617073587634826863973391,.leaf 1099511727167,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 0,.leaf 4,.leaf 0,.leaf 4,.leaf 0],.leaf 1099511727185,.split [.leaf 98313,.leaf 0,.leaf 6,.leaf 0,.leaf 8,.leaf 0,.leaf 6,.leaf 0],.leaf 465436458998377972418809115,.split [.leaf 98313,.leaf 0,.leaf 6,.leaf 0,.leaf 4,.leaf 0,.leaf 4,.leaf 0],.leaf 10404876745643354672639518110223239],.split [.leaf 98313,.split [.leaf 10,.split [.leaf 98313,.leaf 24807273765728155371982453619192497427726351913860534613,.split [.leaf 98313,.leaf 1649267544073,.leaf 3558554744066287058748052590085913498585711587868430803943194831092263610698359000348537920055416919,.leaf 24615711086660111189544384881931111067348304413333755949,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 309485037779693256247940175,.leaf 16,.leaf 16,.leaf 16,.leaf 16],.leaf 10,.leaf 1099511727129,.leaf 10,.leaf 8,.leaf 10,.leaf 8],.split [.leaf 10,.leaf 174592769905760972803847750938780516523025787073671215049298517015381168754775,.leaf 10,.split [.leaf 98313,.leaf 46116861300965477421,.leaf 1649267508269,.split [.leaf 98313,.leaf 27670117244435796031,.leaf 44861351882451477182391916818923757307062745312944944007459735175764015,.leaf 116244408987646848291472250934053598718210516448569159029593380877241896048683,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 10,.leaf 4,.leaf 10,.leaf 4],.leaf 5212579577623517150705259506666541,.split [.leaf 10,.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 20,.split [.leaf 98313,.leaf 1649267544073,.leaf 85819753987915930313746112023694406848740631372393289807,.leaf 20678173160297278045093627193616371035804560550278190356460309698461683077169398892947218413414249077959482557863429576773,.leaf 12,.leaf 12,.leaf 12,.leaf 12,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 20,.leaf 22,.leaf 20],.leaf 10,.leaf 6,.leaf 10,.leaf 8,.leaf 10,.leaf 6],.leaf 24,.split [.leaf 10,.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 20,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 10,.leaf 6,.leaf 10,.leaf 4,.leaf 10,.leaf 4],.leaf 24],.split [.leaf 98313,.leaf 1649267508305,.split [.leaf 10,.leaf 12980742924885334373097480107659821,.leaf 10,.leaf 553220675150725686406306181640490205268022596476322383698876007587553752083355498350554941671674413,.leaf 10,.leaf 4,.leaf 10,.leaf 4],.leaf 310693954087705438056451077,.split [.leaf 10,.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 20,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 10,.leaf 6,.leaf 10,.leaf 8,.leaf 10,.leaf 6],.leaf 24,.split [.leaf 10,.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 20,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 10,.leaf 6,.leaf 10,.leaf 4,.leaf 10,.leaf 4],.leaf 24],.leaf 26,.leaf 26,.leaf 26,.leaf 26],.leaf 28,.leaf 28],.split [.leaf 98313,.leaf 30,.split [.leaf 98313,.split [.leaf 98313,.leaf 32,.leaf 34,.leaf 34,.split [.leaf 98313,.leaf 0,.leaf 6,.leaf 0,.leaf 464227542690365773430460425,.leaf 0,.leaf 6,.leaf 0],.leaf 32,.leaf 34,.leaf 34],.leaf 36,.leaf 36,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 1649267542025,.leaf 0,.leaf 465436468221750009273585673,.leaf 0,.leaf 65561,.leaf 0],.leaf 34,.leaf 34,.leaf 465436468509979857144319747,.leaf 38,.leaf 34,.leaf 34],.split [.leaf 98313,.leaf 32,.leaf 34,.leaf 34,.split [.leaf 98313,.leaf 0,.leaf 6,.leaf 0,.leaf 27670117777011707949,.leaf 0,.leaf 6,.leaf 0],.leaf 32,.leaf 34,.leaf 34],.leaf 36,.leaf 36],.leaf 30],.split [.leaf 1649267508359,.leaf 30,.leaf 28,.leaf 28]]

private theorem w34p37check : Rejected w34p37rules [w34p37r1,w34p37r7,w34p37r2,w34p37r3,w34p37r4,w34p37r5,w34p37r8] :=
  certify _ _ w34p37tree (by decide +kernel)

theorem w34p37 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p37rules)
    (h1 : f 12 * D.d + (f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h7 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (f 15 * D.e + (D.a * D.g + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h5 : f 39 * D.a + (f 38 * (1-D.c) + (f 35 * (1-D.a) + (D.d * D.e + (-1)))) = 0)
    (h8 : f 68 * D.d + (f 67 * D.a + (f 65 * D.g + (f 63 * (1-D.a) + (D.c * D.e + (-1))))) = 0)
    : False := by
  apply w34p37check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_md (hf 12)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mt (hf 38)) D.rep_ma (hf 39)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_mg (hf 65)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h8

end Letac.Wide
