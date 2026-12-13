module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P93

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p121r2 : List Pick := (choose 19 md [((Quad.plus mce (Quad.plus mag (Quad.opposite mI))),[])])
def w34p121r3 : List Pick := (choose 22 me [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])])
def w34p121r1 : List Pick := (choose 12 md (choose 9 mg [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p121r5 : List Pick := (choose 38 mt (choose 37 mg (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])])))
def w34p121r7 : List Pick := (choose 75 md (choose 74 ma (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))

def w34p121rules : Rules := [[45, 70], [24, 74], [19, 76], [24, 44], [18, 77], [18, 148], [18, 38, 150], [38, 74], [38, 44]]

private def w34p121tree : Tree :=
  .split [.split [.split [.leaf 98313,.leaf 18446745220465985615,.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.leaf 4,.leaf 0,.leaf 4,.leaf 0],.leaf 311902879907320067231156615],.split [.leaf 98313,.leaf 18446745220465985615,.leaf 6,.leaf 6]],.split [.split [.leaf 98313,.split [.leaf 8,.leaf 0,.leaf 8,.leaf 0,.split [.leaf 98313,.leaf 7788445758074404296093028864593013,.leaf 10,.leaf 10,.leaf 27742175405409374271,.leaf 12,.leaf 10,.leaf 10],.leaf 0,.leaf 14,.leaf 0],.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.leaf 4,.leaf 0,.leaf 4,.leaf 0],.leaf 1099511728207],.leaf 16]]

private theorem w34p121check : Rejected w34p121rules [w34p121r2,w34p121r3,w34p121r1,w34p121r5,w34p121r7] :=
  certify _ _ w34p121tree (by decide +kernel)

theorem w34p121 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p121rules)
    (h2 : f 19 * D.d + (D.c * D.e + (D.a * D.g + (-1))) = 0)
    (h3 : f 22 * D.e + (D.d * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h1 : f 12 * D.d + (f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h5 : f 38 * (1-D.c) + (f 37 * D.g + (f 35 * (1-D.a) + (D.d * D.e + (-1)))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    : False := by
  apply w34p121check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 19)) (by decide) h2
  · exact finish (addChoice ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_md (hf 12)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mg (hf 37)) D.rep_mt (hf 38)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7

end Letac.Wide
