module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis25P34

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p97r5 : List Pick := (choose 51 mg [((Quad.plus mcb (Quad.plus mdt (Quad.opposite mI))),[])])
def w34p97r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p97r6 : List Pick := (choose 67 ma (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])]))
def w34p97r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])])))
def w34p97r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p97r4 : List Pick := (choose 48 mc (choose 46 ma (choose 45 mt [((Quad.plus mdg (Quad.opposite mI)),[])])))
def w34p97r0 : List Pick := (choose 6 mcL (choose 3 mtL (choose 2 mgL (choose 1 meL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))

def w34p97rules : Rules := [[45, 102], [92, 102], [96, 102], [20, 52], [26, 126], [102, 134], [3, 18], [12, 126], [18, 92], [46, 96], [34, 52], [46, 92], [40, 102]]

private def w34p97tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 618970047673097001342438447,.split [.leaf 0,.split [.leaf 98313,.leaf 114328654856452115235368517492505726378208220768395145077881104956414628400438922123734750235,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 0,.leaf 1099511729269,.leaf 0,.leaf 6,.leaf 0,.leaf 6],.leaf 1099511728227,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 10,.leaf 10],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 0,.split [.leaf 98313,.split [.leaf 12,.leaf 18446745757336834313,.leaf 12,.leaf 87112293821618051530369951472718348128337,.leaf 12,.leaf 309485037779693239068102921,.leaf 12,.leaf 1237940085834588806539481205,.leaf 12,.leaf 14,.leaf 12,.leaf 14,.leaf 12,.leaf 14,.leaf 12,.leaf 14],.leaf 16,.leaf 16,.leaf 4,.leaf 4,.leaf 16,.leaf 16],.leaf 0,.split [.leaf 98313,.leaf 10433499980465444080111938685908599604041073927782080398636870910743639,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 16,.leaf 16],.leaf 0,.leaf 20,.leaf 0,.leaf 20],.split [.leaf 0,.split [.leaf 98313,.leaf 87452586471720968530249275738494918004763,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 0,.split [.leaf 98313,.leaf 130668434231914566002488024049206157186331,.leaf 22,.leaf 22,.leaf 18,.leaf 18,.leaf 22,.leaf 22],.leaf 0,.leaf 6,.leaf 0,.leaf 6],.leaf 1099511728225,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 10,.leaf 10],.leaf 24,.leaf 24]]

private theorem w34p97check : Rejected w34p97rules [w34p97r5,w34p97r2,w34p97r6,w34p97r1,w34p97r3,w34p97r4,w34p97r0] :=
  certify _ _ w34p97tree (by decide +kernel)

theorem w34p97 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p97rules)
    (h5 : f 51 * D.g + (D.c * (1-D.a) + (D.d * (1-D.c) + (-1))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1)))) = 0)
    (h6 : f 67 * D.a + (f 63 * (1-D.a) + (D.c * D.e + (-1))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.d * (1-D.a) + (D.a * D.e + (-1))))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h4 : f 48 * D.c + (f 46 * D.a + (f 45 * (1-D.c) + (D.d * D.g + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 3 * (1-D.c) + (f 2 * D.g + (f 1 * D.e + (D.a * (1-D.a) + (-1))))) = 0)
    : False := by
  apply w34p97check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 51)) (by decide) h5
  · exact finish (addChoice (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_ma (hf 67)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) D.rep_mc (hf 48)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mcL (hf 6)) (by decide) h0

end Letac.Wide
