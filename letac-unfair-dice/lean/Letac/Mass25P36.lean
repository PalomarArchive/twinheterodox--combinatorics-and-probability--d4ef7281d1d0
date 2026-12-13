module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P191

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w25p36r3 : List Pick := [((Quad.plus mcd (Quad.plus mag (Quad.opposite mI))),[])]
def w25p36r1 : List Pick := (choose 13 mc (choose 11 mt [((Quad.plus mad (Quad.opposite mI)),[])]))
def w25p36r2 : List Pick := (choose 17 mg (choose 15 md [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])]))
def w25p36r4 : List Pick := (choose 31 mg (choose 29 md [((Quad.plus mce (Quad.plus mat (Quad.opposite mI))),[])]))
def w25p36r5 : List Pick := (choose 61 ma (choose 56 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))

def w25p36rules : Rules := [[30, 63], [30, 122], [34, 122], [31, 62], [26, 30], [26, 58]]

private def w25p36tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 0,.leaf 0,.split [.leaf 98313,.leaf 1649267543049,.leaf 2,.leaf 2],.leaf 10404877055128364421925919055383687],.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267543049,.leaf 4,.leaf 4],.leaf 6,.leaf 6],.leaf 10425159155247006343062387324782727],.split [.leaf 98313,.leaf 8,.split [.leaf 98313,.leaf 10,.leaf 6,.leaf 6],.leaf 8],.leaf 1099511727113]]

private theorem w25p36check : Rejected w25p36rules [w25p36r3,w25p36r1,w25p36r2,w25p36r4,w25p36r5] :=
  certify _ _ w25p36tree (by decide +kernel)

theorem w25p36 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w25p36rules)
    (h3 : D.c * D.d + (D.a * D.g + (-1)) = 0)
    (h1 : f 13 * D.c + (f 11 * (1-D.c) + (D.a * D.d + (-1))) = 0)
    (h2 : f 17 * D.g + (f 15 * D.d + (D.c * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h4 : f 31 * D.g + (f 29 * D.d + (D.c * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h5 : f 61 * D.a + (f 56 * (1-D.a) + (D.c * D.g + (-1))) = 0)
    : False := by
  apply w25p36check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcd.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mad.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 11)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 15)) D.rep_mg (hf 17)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 29)) D.rep_mg (hf 31)) (by decide) h4
  · exact finish (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 56)) D.rep_ma (hf 61)) (by decide) h5

end Letac.Wide
