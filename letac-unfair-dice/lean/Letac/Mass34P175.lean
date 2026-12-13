module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P137

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p175r5 : List Pick := (choose 37 mg [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])])
def w34p175r6 : List Pick := (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])])
def w34p175r3 : List Pick := (choose 26 md (choose 22 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])]))
def w34p175r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL [((Quad.plus mabL (Quad.opposite mIL)),[])])))
def w34p175r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p175r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt [((Quad.plus mag (Quad.opposite mI)),[])])))
def w34p175r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])]))))

def w34p175rules : Rules := [[44, 85], [10, 27], [6, 10, 52], [24, 41], [20, 24, 52], [11, 26], [45, 84], [10, 84], [12, 84], [52, 74], [59, 74], [68, 84], [38, 74], [25, 40], [24, 74]]

private def w34p175tree : Tree :=
  .split [.split [.split [.leaf 98313,.leaf 0,.split [.leaf 98311,.leaf 464227533466993736575716379,.split [.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 4116975477906728829613696572833048217686197164457937334576616275,.leaf 309485037779692689312287825,.leaf 1099511730203,.leaf 65599],.leaf 4,.split [.leaf 98313,.leaf 464227533755224129907298331,.split [.leaf 6,.leaf 6,.leaf 6,.leaf 6,.leaf 2929180728539337298502634193732920276071074182102502921549895158625386081122601047319,.leaf 2923003408052501721532344772062339995853404607563,.leaf 1099511731299,.leaf 65635],.leaf 8,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 1099511729417,.leaf 1099511729179,.leaf 4],.leaf 0],.split [.leaf 12,.split [.leaf 98311,.leaf 1443030425044397122869821729444334800580160154602804032559025269,.leaf 14,.leaf 14,.leaf 16,.leaf 16,.leaf 14,.leaf 14],.leaf 12,.leaf 466645384817992060427667555]],.split [.split [.leaf 98313,.leaf 0,.leaf 18,.leaf 0],.split [.leaf 12,.split [.leaf 98311,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 20,.leaf 131689283908543252358773702484896690278665,.leaf 20,.leaf 17499198289125390796335282078688276259339941336936577338346756887586358843611154716705,.leaf 20,.leaf 1099511728189,.leaf 20,.leaf 1099511728263,.leaf 20,.leaf 22,.leaf 20,.leaf 22,.leaf 20,.leaf 22,.leaf 20,.leaf 22],.leaf 24,.leaf 24,.leaf 26,.leaf 26,.leaf 26,.leaf 26],.leaf 28,.leaf 28,.leaf 10,.leaf 10,.leaf 10,.leaf 10],.leaf 14,.leaf 14,.leaf 16,.leaf 16,.leaf 14,.leaf 14],.leaf 12,.leaf 18]]]

private theorem w34p175check : Rejected w34p175rules [w34p175r5,w34p175r6,w34p175r3,w34p175r0,w34p175r1,w34p175r2,w34p175r4] :=
  certify _ _ w34p175tree (by decide +kernel)

theorem w34p175 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p175rules)
    (h5 : f 37 * D.g + (D.c * (1-D.a) + (D.d * D.e + (-1))) = 0)
    (h6 : f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1))) = 0)
    (h3 : f 26 * D.d + (f 22 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (D.a * (1-D.a) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (D.a * D.e + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (D.a * D.g + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (f 29 * D.e + (D.d * (1-D.a) + (-1))))) = 0)
    : False := by
  apply w34p175check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 37)) (by decide) h5
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) (by decide) h6
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4

end Letac.Wide
