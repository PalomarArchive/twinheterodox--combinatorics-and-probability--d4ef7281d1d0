module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place33P15

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w25p30r3 : List Pick := [((Quad.plus mce (Quad.plus mag (Quad.opposite mI))),[])]
def w25p30r2 : List Pick := (choose 17 mg [((Quad.plus mcd (Quad.plus mae (Quad.opposite mI))),[])])
def w25p30r1 : List Pick := (choose 10 mg (choose 9 me [((Quad.plus mcb (Quad.plus mad (Quad.opposite mI))),[])]))
def w25p30r5 : List Pick := (choose 61 ma (choose 56 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))

def w25p30rules : Rules := [[18, 35], [20, 122], [19, 34], [34, 122]]

private def w25p30tree : Tree :=
  .split [.split [.split [.leaf 98313,.leaf 0,.split [.leaf 98313,.leaf 7788445604540834428406610775870473,.leaf 2,.leaf 2],.leaf 0],.split [.leaf 4,.split [.leaf 98313,.leaf 88133140820968822529269814531360169233435,.leaf 6,.leaf 6],.leaf 4,.leaf 1099511728263]]]

private theorem w25p30check : Rejected w25p30rules [w25p30r3,w25p30r2,w25p30r1,w25p30r5] :=
  certify _ _ w25p30tree (by decide +kernel)

theorem w25p30 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w25p30rules)
    (h3 : D.c * D.e + (D.a * D.g + (-1)) = 0)
    (h2 : f 17 * D.g + (D.c * D.d + (D.a * D.e + (-1))) = 0)
    (h1 : f 10 * D.g + (f 9 * D.e + (D.c * (1-D.a) + (D.a * D.d + (-1)))) = 0)
    (h5 : f 61 * D.a + (f 56 * (1-D.a) + (D.c * D.g + (-1))) = 0)
    : False := by
  apply w25p30check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcd.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 17)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mad.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 9)) D.rep_mg (hf 10)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 56)) D.rep_ma (hf 61)) (by decide) h5

end Letac.Wide
