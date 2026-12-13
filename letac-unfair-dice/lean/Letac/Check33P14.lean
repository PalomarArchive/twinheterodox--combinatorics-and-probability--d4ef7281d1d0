module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis25P33

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g33p14r4 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])]
def g33p14r2 : List Pick := (append 16 md [((Quad.plus mce (Quad.plus mat (Quad.opposite mI))),[])])
def g33p14r0 : List Pick := (append 5 mcL (append 4 mdL (append 2 mtL [((Quad.plus mabL (Quad.opposite mIL)),[])])))
def g33p14r1 : List Pick := (append 11 mc (append 10 md (append 8 mt [((Quad.plus mae (Quad.opposite mI)),[])])))

def g33p14rules : Rules := []

private def g33p14tree : Tree :=
  .split [.split [.leaf 24580,.split [.leaf 24579,.leaf 116056883366748435217687053,.leaf 6917529306813981206,.split [.leaf 24580,.leaf 32837251653056176888665966215653482357517,.leaf 3245185615164450334612744625480452,.leaf 116661346312584409385034574,.leaf 1957252644622658364138751770256138,.leaf 274877932375,.leaf 274877932301,.leaf 16415],.split [.leaf 24580,.leaf 193428138127927573099897613,.leaf 6917529311108948740,.leaf 1957252644622658364138751770256138,.leaf 116056883366748297778717517,.leaf 274877932375,.leaf 274877932301,.leaf 16415],.leaf 16388,.leaf 274877932045,.leaf 16397]]]

private theorem g33p14check : Refuted g33p14rules [g33p14r4,g33p14r2,g33p14r0,g33p14r1] :=
  Grid.certified _ _ g33p14tree (by decide +kernel)

theorem g33p14 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g33p14rules)
    (h4 : D.c * (1-D.a) + (D.d * D.e + (-1)) = 0)
    (h2 : f 16 * D.d + (D.c * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h0 : f 5 * D.c + (f 4 * D.d + (f 2 * (1-D.c) + (D.a * (1-D.a) + (-1)))) = 0)
    (h1 : f 11 * D.c + (f 10 * D.d + (f 8 * (1-D.c) + (D.a * D.e + (-1)))) = 0)
    : False := by
  apply g33p14check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl
  · exact ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := f)).finish (by decide) h4
  · exact (((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := f)).step D.rep_md (hf 16)).finish (by decide) h2
  · exact (((((D.rep_mabL.add D.rep_mIL.neg).init (f := f)).step D.rep_mtL (hf 2)).step D.rep_mdL (hf 4)).step D.rep_mcL (hf 5)).finish (by decide) h0
  · exact (((((D.rep_mae.add D.rep_mI.neg).init (f := f)).step D.rep_mt (hf 8)).step D.rep_md (hf 10)).step D.rep_mc (hf 11)).finish (by decide) h1

end Letac.Grid
