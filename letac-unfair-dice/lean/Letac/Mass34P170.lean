module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P107

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p170r3 : List Pick := (choose 22 me [((Quad.plus mdb (Quad.plus mat (Quad.opposite mI))),[])])
def w34p170r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mag (Quad.opposite mI)),[])]))
def w34p170r5 : List Pick := (choose 46 ma (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])]))
def w34p170r4 : List Pick := (choose 41 mc (choose 39 ma (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])])))
def w34p170r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p170r7 : List Pick := (choose 61 md (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])])))
def w34p170r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))
def w34p170r8 : List Pick := (choose 81 maH (choose 79 mgH (choose 78 meH (choose 77 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])]))))

def w34p170rules : Rules := [[44, 78], [44, 82], [44, 117], [34, 122], [19, 34], [100, 159], [34, 162], [24, 41], [26, 100], [34, 106], [34, 92], [40, 44]]

private def w34p170tree : Tree :=
  .split [.leaf 98313,.split [.leaf 98313,.split [.split [.leaf 98313,.leaf 7788445603331908320562129435429933,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 4,.leaf 4,.leaf 131349001419927849019863834390080075698715,.leaf 88133140861533483367300153350641831450139,.leaf 4,.leaf 4,.leaf 6,.leaf 6],.split [.leaf 4,.leaf 4,.split [.leaf 8,.split [.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 24519930880360712870148538842410474593418457867521989387,.leaf 5846006681353183181140921007057928687808877271139,.leaf 1099511727149,.leaf 1099511728173,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 12,.leaf 12,.leaf 12,.leaf 12],.leaf 8,.leaf 174224584945675775681841410426282415723565,.leaf 8,.leaf 14,.leaf 8,.leaf 14,.leaf 8,.leaf 16,.leaf 8,.leaf 16,.leaf 8,.leaf 14,.leaf 8,.leaf 14],.leaf 825966179747958188593658111533016661531175572755325295937066035,.leaf 4,.leaf 4,.leaf 6,.leaf 6],.leaf 1099511727221,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 20,.leaf 20],.leaf 22,.leaf 22]]

private theorem w34p170check : Rejected w34p170rules [w34p170r3,w34p170r2,w34p170r5,w34p170r4,w34p170r6,w34p170r7,w34p170r1,w34p170r8] :=
  certify _ _ w34p170tree (by decide +kernel)

theorem w34p170 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p170rules)
    (h3 : f 22 * D.e + (D.d * (1-D.a) + (D.a * (1-D.c) + (-1))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.a * D.g + (-1))) = 0)
    (h5 : f 46 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1)))) = 0)
    (h4 : f 41 * D.c + (f 39 * D.a + (f 35 * (1-D.a) + (D.d * D.e + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1))))) = 0)
    (h7 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    (h8 : f 81 * D.a + (f 79 * D.g + (f 78 * D.e + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1))))) = 0)
    : False := by
  apply w34p170check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mdb.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) D.rep_ma (hf 46)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_ma (hf 39)) D.rep_mc (hf 41)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_meH (hf 78)) D.rep_mgH (hf 79)) D.rep_maH (hf 81)) (by decide) h8

end Letac.Wide
