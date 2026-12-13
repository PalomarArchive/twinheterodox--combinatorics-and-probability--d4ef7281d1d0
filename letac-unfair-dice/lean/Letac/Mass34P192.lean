module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P38

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p192r2 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.plus mag (Quad.opposite mI)))),[])]
def w34p192r3 : List Pick := [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])]
def w34p192r1 : List Pick := (choose 13 mc (choose 10 mt [((Quad.plus mae (Quad.opposite mI)),[])]))
def w34p192r5 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p192r4 : List Pick := (choose 34 mc (choose 31 mt (choose 30 mg [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p192r6 : List Pick := (choose 75 md (choose 74 ma (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))

def w34p192rules : Rules := [[20, 61], [20, 148], [107, 150], [68, 98], [20, 106], [26, 98], [21, 60], [62, 106]]

private def w34p192tree : Tree :=
  .split [.split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 0,.split [.leaf 98313,.leaf 1472919836993576351207056783557033913887745971227,.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 0,.leaf 1099511729233,.leaf 0,.leaf 6,.leaf 0,.leaf 6],.leaf 8,.leaf 8],.split [.leaf 98313,.leaf 10,.split [.leaf 98313,.leaf 12,.leaf 14,.leaf 12,.leaf 20759159550770251060328584650965459217864472887134322582220133082665243,.leaf 12,.leaf 14,.leaf 12],.leaf 10],.leaf 309485028628378779071383853]]]

private theorem w34p192check : Rejected w34p192rules [w34p192r2,w34p192r3,w34p192r1,w34p192r5,w34p192r4,w34p192r6] :=
  certify _ _ w34p192tree (by decide +kernel)

theorem w34p192 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p192rules)
    (h2 : D.c * (1-D.a) + (D.d * D.e + (D.a * D.g + (-1))) = 0)
    (h3 : D.d * D.g + (D.a * (1-D.c) + (-1)) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (D.a * D.e + (-1))) = 0)
    (h5 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 30 * D.g + (D.d * (1-D.a) + (-1)))) = 0)
    (h6 : f 75 * D.d + (f 74 * D.a + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    : False := by
  apply w34p192check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mde.add (D.rep_mag.add D.rep_mI.neg))).init (f := literal f)) (by decide) h2
  · exact finish ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 30)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h6

end Letac.Wide
