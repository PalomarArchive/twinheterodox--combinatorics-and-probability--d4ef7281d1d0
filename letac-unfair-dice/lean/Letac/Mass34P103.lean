module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P178

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p103r2 : List Pick := [((Quad.plus mce (Quad.plus mag (Quad.opposite mI))),[])]
def w34p103r1 : List Pick := (choose 13 mc (choose 10 mt [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p103r3 : List Pick := (choose 26 md (choose 22 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])]))
def w34p103r6 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])]))
def w34p103r5 : List Pick := (choose 48 mc (choose 45 mt (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])])))

def w34p103rules : Rules := [[20, 52], [26, 44], [52, 90]]

private def w34p103tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.leaf 18446745220465985575,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 2,.split [.leaf 98313,.leaf 1649267543049,.split [.leaf 98313,.leaf 464227533827281174189477915,.leaf 4,.leaf 4,.leaf 2192252588025920733899663553067430291781099622427,.leaf 7849292985676433559807285725859847,.leaf 4,.leaf 4],.leaf 65557],.leaf 2],.leaf 1099511727131]]

private theorem w34p103check : Rejected w34p103rules [w34p103r2,w34p103r1,w34p103r3,w34p103r6,w34p103r5] :=
  certify _ _ w34p103tree (by decide +kernel)

theorem w34p103 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p103rules)
    (h2 : D.c * D.e + (D.a * D.g + (-1)) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 22 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1))) = 0)
    (h5 : f 48 * D.c + (f 45 * (1-D.c) + (f 42 * (1-D.a) + (D.d * D.g + (-1)))) = 0)
    : False := by
  apply w34p103check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_mt (hf 45)) D.rep_mc (hf 48)) (by decide) h5

end Letac.Wide
