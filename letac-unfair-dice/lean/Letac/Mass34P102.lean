module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P183

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p102r2 : List Pick := [((Quad.plus mce (Quad.plus mag (Quad.opposite mI))),[])]
def w34p102r3 : List Pick := [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])]
def w34p102r6 : List Pick := (choose 61 md [((Quad.plus mcb (Quad.opposite mI)),[])])
def w34p102r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])])))
def w34p102r5 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))

def w34p102rules : Rules := [[98, 122], [102, 122], [20, 106]]

private def w34p102tree : Tree :=
  .split [.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 5232862146805368075118614295972873,.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 1099511728245,.leaf 87792855857899760656625348447827331812361,.leaf 1099511729251,.leaf 65599,.leaf 65671]]]]

private theorem w34p102check : Rejected w34p102rules [w34p102r2,w34p102r3,w34p102r6,w34p102r1,w34p102r5] :=
  certify _ _ w34p102tree (by decide +kernel)

theorem w34p102 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p102rules)
    (h2 : D.c * D.e + (D.a * D.g + (-1)) = 0)
    (h3 : D.d * D.g + (D.a * (1-D.c) + (-1)) = 0)
    (h6 : f 61 * D.d + (D.c * (1-D.a) + (-1)) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.d * (1-D.a) + (D.a * D.e + (-1))))) = 0)
    (h5 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    : False := by
  apply w34p102check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) (by decide) h2
  · exact finish ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 61)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h5

end Letac.Wide
