module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place33P9

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w25p39r2 : List Pick := [((Quad.plus mcd (Quad.plus mae (Quad.opposite mI))),[])]
def w25p39r3 : List Pick := (choose 22 md [((Quad.plus mce (Quad.plus mag (Quad.opposite mI))),[])])
def w25p39r1 : List Pick := (choose 13 mc (choose 11 mt [((Quad.plus mad (Quad.opposite mI)),[])]))
def w25p39r4 : List Pick := (choose 30 me (choose 29 md [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])]))

def w25p39rules : Rules := [[45, 60], [26, 58], [44, 61], [26, 44]]

private def w25p39tree : Tree :=
  .split [.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 5212579737201725556008581580557321,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 2,.leaf 0,.leaf 0],.leaf 1099511728137],.split [.leaf 98313,.split [.leaf 4,.leaf 4,.leaf 1031654249029982843558093388128387557273582828562931636456623185,.leaf 310693972534449524650970247],.leaf 6,.leaf 6]]]

private theorem w25p39check : Rejected w25p39rules [w25p39r2,w25p39r3,w25p39r1,w25p39r4] :=
  certify _ _ w25p39tree (by decide +kernel)

theorem w25p39 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w25p39rules)
    (h2 : D.c * D.d + (D.a * D.e + (-1)) = 0)
    (h3 : f 22 * D.d + (D.c * D.e + (D.a * D.g + (-1))) = 0)
    (h1 : f 13 * D.c + (f 11 * (1-D.c) + (D.a * D.d + (-1))) = 0)
    (h4 : f 30 * D.e + (f 29 * D.d + (D.c * D.g + (D.a * (1-D.c) + (-1)))) = 0)
    : False := by
  apply w25p39check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcd.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) (by decide) h2
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 22)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mad.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 11)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 29)) D.rep_me (hf 30)) (by decide) h4

end Letac.Wide
