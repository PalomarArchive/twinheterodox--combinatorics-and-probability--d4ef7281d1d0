module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P23

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p160r2 : List Pick := (choose 15 me [((Quad.plus mcb (Quad.plus mag (Quad.opposite mI))),[])])
def w34p160r3 : List Pick := (choose 22 me [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])])
def w34p160r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p160r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p160r7 : List Pick := (choose 68 md (choose 67 ma (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])])))
def w34p160r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))

def w34p160rules : Rules := [[30, 134], [30, 136], [62, 106], [68, 98], [68, 126], [30, 58, 68], [30, 44, 106], [24, 30], [26, 30], [30, 44, 68]]

private def w34p160tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 131008716456858636031473253561585742449745,.leaf 309485037779693247658035281,.leaf 311902879907320067231156287,.leaf 18446745765926766679,.leaf 65635,.leaf 1099511728191,.leaf 65671],.split [.leaf 98313,.split [.leaf 98313,.leaf 7788445602122982789177902182272081,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 2197961664547898360222007486991401070453271400731,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 27742174821293853759,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 4,.leaf 4,.leaf 4,.leaf 4],.split [.leaf 98313,.split [.leaf 98313,.leaf 3659463563215659073706746580310929149764370043419,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 7808728471118436689791089400418879,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 27742174821293853759,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 4,.leaf 4,.leaf 4,.leaf 4],.split [.leaf 98313,.leaf 6,.split [.leaf 98313,.leaf 8,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 6,.leaf 309485037851750837400995921,.leaf 6,.leaf 1099511728191,.leaf 6],.leaf 10,.leaf 18446745194696115225,.leaf 10],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 174592769905760971196872926786820877671178908500621591028594925606957937135699,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 36875675413587177139138646405615574921608368194528021837,.leaf 1099511727185,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.split [.leaf 98313,.split [.leaf 98313,.leaf 10379580083917230219453860738754940125659677931416316679255051382886739,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.leaf 17308286378981895046687532159954812328192595927088153420212888133538845,.leaf 1649267541001,.leaf 24519930897487684502052828836856565847951555767688042065,.leaf 14,.leaf 14,.leaf 14,.leaf 14,.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 14,.leaf 14,.leaf 14,.leaf 14],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 1472919751242399320767072354348880062168854269015,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.split [.leaf 98313,.split [.leaf 98313,.leaf 464227533755224129907266069,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 464227533755224129907266069,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 1649267508359,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 18,.leaf 18,.leaf 18,.leaf 18]]]

private theorem w34p160check : Rejected w34p160rules [w34p160r2,w34p160r3,w34p160r4,w34p160r6,w34p160r7,w34p160r1] :=
  certify _ _ w34p160tree (by decide +kernel)

theorem w34p160 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p160rules)
    (h2 : f 15 * D.e + (D.c * (1-D.a) + (D.a * D.g + (-1))) = 0)
    (h3 : f 22 * D.e + (D.d * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1))))) = 0)
    (h7 : f 68 * D.d + (f 67 * D.a + (f 63 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    : False := by
  apply w34p160check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 15)) (by decide) h2
  · exact finish (addChoice ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_ma (hf 67)) D.rep_md (hf 68)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1

end Letac.Wide
