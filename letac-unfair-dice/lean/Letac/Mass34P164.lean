module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place24P2

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p164r2 : List Pick := [((Quad.plus mce (Quad.plus mag (Quad.opposite mI))),[])]
def w34p164r5 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])]
def w34p164r3 : List Pick := (choose 26 md [((Quad.plus mat (Quad.opposite mI)),[])])
def w34p164r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p164r7 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])])))

def w34p164rules : Rules := [[52, 58], [52, 62], [68, 98]]

private def w34p164tree : Tree :=
  .split [.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.leaf 2,.leaf 0,.split [.leaf 98313,.leaf 4,.leaf 309485028700436407469051925,.leaf 4,.leaf 20732200221167334127476745652417306283578464912734811349967498104901719,.leaf 4,.leaf 1099511730239,.leaf 4],.leaf 0,.leaf 2,.leaf 0]]]]

private theorem w34p164check : Rejected w34p164rules [w34p164r2,w34p164r5,w34p164r3,w34p164r4,w34p164r7] :=
  certify _ _ w34p164tree (by decide +kernel)

theorem w34p164 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p164rules)
    (h2 : D.c * D.e + (D.a * D.g + (-1)) = 0)
    (h5 : D.c * (1-D.a) + (D.d * D.e + (-1)) = 0)
    (h3 : f 26 * D.d + (D.a * (1-D.c) + (-1)) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h7 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1))))) = 0)
    : False := by
  apply w34p164check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) (by decide) h2
  · exact finish ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) (by decide) h5
  · exact finish (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h7

end Letac.Wide
