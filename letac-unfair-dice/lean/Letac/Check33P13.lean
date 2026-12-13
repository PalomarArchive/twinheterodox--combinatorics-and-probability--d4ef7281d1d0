module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place33P14

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g33p13r2 : List Pick := [((Quad.plus mde (Quad.plus mat (Quad.opposite mI))),[])]
def g33p13r5 : List Pick := (append 37 me [((Quad.plus mcb (Quad.opposite mI)),[])])
def g33p13r1 : List Pick := (append 11 mc (append 8 mt [((Quad.plus mae (Quad.opposite mI)),[])]))
def g33p13r3 : List Pick := (append 23 mc (append 20 mt [((Quad.plus mdb (Quad.opposite mI)),[])]))
def g33p13r4 : List Pick := (append 33 ma (append 30 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])]))

def g33p13rules : Rules := []

private def g33p13tree : Tree :=
  .split [.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.leaf 368229948274282582586972748982255890425861678093,.leaf 274877932557,.leaf 16415],.leaf 412316885252,.leaf 4611686298674029324],.split [.leaf 24580,.leaf 412316885252,.leaf 6917529311108948758,.leaf 4611686307263963916],.leaf 4611686441481691670]]]

private theorem g33p13check : Refuted g33p13rules [g33p13r2,g33p13r5,g33p13r1,g33p13r3,g33p13r4] :=
  Grid.certified _ _ g33p13tree (by decide +kernel)

theorem g33p13 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g33p13rules)
    (h2 : D.d * D.e + (D.a * (1-D.c) + (-1)) = 0)
    (h5 : f 37 * D.e + (D.c * (1-D.a) + (-1)) = 0)
    (h1 : f 11 * D.c + (f 8 * (1-D.c) + (D.a * D.e + (-1))) = 0)
    (h3 : f 23 * D.c + (f 20 * (1-D.c) + (D.d * (1-D.a) + (-1))) = 0)
    (h4 : f 33 * D.a + (f 30 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1)))) = 0)
    : False := by
  apply g33p13check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact ((D.rep_mde.add (D.rep_mat.add D.rep_mI.neg)).init (f := f)).finish (by decide) h2
  · exact (((D.rep_mcb.add D.rep_mI.neg).init (f := f)).step D.rep_me (hf 37)).finish (by decide) h5
  · exact ((((D.rep_mae.add D.rep_mI.neg).init (f := f)).step D.rep_mt (hf 8)).step D.rep_mc (hf 11)).finish (by decide) h1
  · exact ((((D.rep_mdb.add D.rep_mI.neg).init (f := f)).step D.rep_mt (hf 20)).step D.rep_mc (hf 23)).finish (by decide) h3
  · exact ((((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := f)).step D.rep_mb (hf 30)).step D.rep_ma (hf 33)).finish (by decide) h4

end Letac.Grid
