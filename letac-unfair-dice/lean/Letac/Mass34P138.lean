module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P128

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p138r3 : List Pick := [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])]
def w34p138r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mdb (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p138r5 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p138r6 : List Pick := (choose 61 md (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])]))
def w34p138r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])])))

def w34p138rules : Rules := [[40, 98], [18, 122], [20, 106], [26, 114]]

private def w34p138tree : Tree :=
  .split [.split [.leaf 98313,.leaf 1099511727129,.split [.leaf 98313,.leaf 0,.split [.leaf 98313,.leaf 7829010421330277050768947905924123,.leaf 464227533539050780857830775,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 2,.leaf 4,.leaf 2]],.leaf 0],.leaf 1099511727131]]

private theorem w34p138check : Rejected w34p138rules [w34p138r3,w34p138r2,w34p138r5,w34p138r6,w34p138r1] :=
  certify _ _ w34p138tree (by decide +kernel)

theorem w34p138 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p138rules)
    (h3 : D.d * D.g + (D.a * (1-D.c) + (-1)) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.g + (-1)))) = 0)
    (h5 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1)))) = 0)
    (h6 : f 61 * D.d + (f 57 * D.e + (D.c * (1-D.a) + (-1))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1)))) = 0)
    : False := by
  apply w34p138check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h5
  · exact finish (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_md (hf 61)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1

end Letac.Wide
