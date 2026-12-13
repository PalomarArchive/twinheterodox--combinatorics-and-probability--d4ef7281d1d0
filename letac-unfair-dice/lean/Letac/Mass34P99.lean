module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P185

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p99r3 : List Pick := [((Quad.plus mce (Quad.plus mdg (Quad.plus mat (Quad.opposite mI)))),[])]
def w34p99r2 : List Pick := (choose 19 md [((Quad.plus mcb (Quad.plus mag (Quad.opposite mI))),[])])
def w34p99r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])])))
def w34p99r5 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def w34p99r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))
def w34p99r4 : List Pick := (choose 41 mc (choose 38 mt (choose 37 mg (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])]))))

def w34p99rules : Rules := [[18, 38], [38, 98], [38, 102], [20, 106], [4, 21], [6, 106], [70, 103], [38, 74], [19, 76]]

private def w34p99tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 0,.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 2,.split [.leaf 98311,.leaf 8,.leaf 10,.leaf 8,.leaf 27670117261615665489,.leaf 8,.leaf 10,.leaf 8,.leaf 1649267540999,.leaf 8,.leaf 10,.leaf 8,.split [.leaf 98313,.leaf 12,.leaf 14,.leaf 12,.leaf 16,.leaf 12,.leaf 16,.leaf 12,.leaf 1649267508251,.leaf 12,.leaf 14,.leaf 12,.leaf 16,.leaf 12,.leaf 16,.leaf 12],.leaf 8,.leaf 10,.leaf 8],.leaf 2,.leaf 4,.leaf 2],.leaf 0,.leaf 65599,.leaf 0]]]

private theorem w34p99check : Rejected w34p99rules [w34p99r3,w34p99r2,w34p99r1,w34p99r5,w34p99r0,w34p99r4] :=
  certify _ _ w34p99tree (by decide +kernel)

theorem w34p99 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p99rules)
    (h3 : D.c * D.e + (D.d * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h2 : f 19 * D.d + (D.c * (1-D.a) + (D.a * D.g + (-1))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.d * (1-D.a) + (D.a * D.e + (-1))))) = 0)
    (h5 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (D.a * (1-D.a) + (-1))))) = 0)
    (h4 : f 41 * D.c + (f 38 * (1-D.c) + (f 37 * D.g + (f 35 * (1-D.a) + (D.d * D.e + (-1))))) = 0)
    : False := by
  apply w34p99check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mce.add (D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg))).init (f := literal f)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 19)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mg (hf 37)) D.rep_mt (hf 38)) D.rep_mc (hf 41)) (by decide) h4

end Letac.Wide
