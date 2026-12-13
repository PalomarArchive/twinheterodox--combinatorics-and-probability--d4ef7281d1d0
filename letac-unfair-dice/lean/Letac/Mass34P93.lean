module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P153

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p93r3 : List Pick := [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])]
def w34p93r5 : List Pick := (choose 61 md [((Quad.plus mcb (Quad.opposite mI)),[])])
def w34p93r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p93r4 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])]))
def w34p93r6 : List Pick := (choose 67 ma (choose 63 mb [((Quad.plus mce (Quad.opposite mI)),[])]))
def w34p93r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])])))

def w34p93rules : Rules := [[98, 122], [18, 35], [20, 106], [34, 106], [40, 126]]

private def w34p93tree : Tree :=
  .split [.split [.leaf 98313,.split [.split [.leaf 98313,.leaf 0,.split [.leaf 98313,.leaf 1649267541001,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 414590052294497827680320896344260349017786766377471475642961967,.leaf 2,.leaf 4,.leaf 2],.leaf 18446745765926767661],.leaf 0],.split [.leaf 98313,.leaf 0,.leaf 6,.leaf 6],.split [.leaf 98313,.leaf 0,.split [.leaf 98313,.leaf 8,.leaf 2197961577435612408179356072418965485128727498833,.leaf 8],.leaf 0],.leaf 65671]]]

private theorem w34p93check : Rejected w34p93rules [w34p93r3,w34p93r5,w34p93r2,w34p93r4,w34p93r6,w34p93r1] :=
  certify _ _ w34p93tree (by decide +kernel)

theorem w34p93 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p93rules)
    (h3 : D.d * D.g + (D.a * (1-D.c) + (-1)) = 0)
    (h5 : f 61 * D.d + (D.c * (1-D.a) + (-1)) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1)))) = 0)
    (h4 : f 53 * D.a + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1))) = 0)
    (h6 : f 67 * D.a + (f 63 * (1-D.a) + (D.c * D.e + (-1))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.d * (1-D.a) + (D.a * D.e + (-1))))) = 0)
    : False := by
  apply w34p93check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 61)) (by decide) h5
  · exact finish (addChoice (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h4
  · exact finish (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 63)) D.rep_ma (hf 67)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1

end Letac.Wide
