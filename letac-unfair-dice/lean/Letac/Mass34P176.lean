module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P127

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p176r5 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])]
def w34p176r3 : List Pick := (choose 26 md [((Quad.plus mat (Quad.opposite mI)),[])])
def w34p176r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mag (Quad.opposite mI)),[])]))
def w34p176r4 : List Pick := (choose 34 mc (choose 31 mt [((Quad.plus mdb (Quad.opposite mI)),[])]))
def w34p176r6 : List Pick := (choose 46 ma (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])]))
def w34p176r7 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])])))

def w34p176rules : Rules := [[52, 62], [68, 98], [85, 100], [40, 84]]

private def w34p176tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.leaf 27670117227255924763,.split [.leaf 98313,.leaf 0,.split [.split [.leaf 98313,.leaf 2,.leaf 4,.leaf 4,.leaf 620278109699684256022581857864361240787936627480704625454256215,.leaf 2,.leaf 4,.leaf 4],.leaf 6,.leaf 2928712354586617780205237855780704924489497022509,.leaf 6],.leaf 0],.leaf 65617]]]

private theorem w34p176check : Rejected w34p176rules [w34p176r5,w34p176r3,w34p176r2,w34p176r4,w34p176r6,w34p176r7] :=
  certify _ _ w34p176tree (by decide +kernel)

theorem w34p176 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p176rules)
    (h5 : D.c * (1-D.a) + (D.d * D.e + (-1)) = 0)
    (h3 : f 26 * D.d + (D.a * (1-D.c) + (-1)) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.a * D.g + (-1))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (D.d * (1-D.a) + (-1))) = 0)
    (h6 : f 46 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1)))) = 0)
    (h7 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1))))) = 0)
    : False := by
  apply w34p176check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) (by decide) h5
  · exact finish (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) D.rep_ma (hf 46)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h7

end Letac.Wide
