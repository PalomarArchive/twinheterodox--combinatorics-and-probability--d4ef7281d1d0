module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis25P35

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g33p9r3 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])]
def g33p9r2 : List Pick := (append 13 me [((Quad.plus mat (Quad.opposite mI)),[])])
def g33p9r1 : List Pick := (append 11 mc (append 8 mt [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])]))
def g33p9r4 : List Pick := (append 33 ma (append 30 mb [((Quad.plus mdt (Quad.opposite mI)),[])]))
def g33p9r5 : List Pick := (append 45 ma (append 42 mb [((Quad.plus mce (Quad.opposite mI)),[])]))

def g33p9rules : Rules := []

private def g33p9tree : Tree :=
  .split [.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.leaf 365375442340116664591668195160801530066753315853,.leaf 412316885252,.leaf 4611686448997884950],.leaf 1957252642809269616702397687571222,.leaf 4611686308337705738],.leaf 4611686440407949847,.leaf 274877932045]]]

private theorem g33p9check : Refuted g33p9rules [g33p9r3,g33p9r2,g33p9r1,g33p9r4,g33p9r5] :=
  Grid.certified _ _ g33p9tree (by decide +kernel)

theorem g33p9 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g33p9rules)
    (h3 : D.c * (1-D.a) + (D.d * D.e + (-1)) = 0)
    (h2 : f 13 * D.e + (D.a * (1-D.c) + (-1)) = 0)
    (h1 : f 11 * D.c + (f 8 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h4 : f 33 * D.a + (f 30 * (1-D.a) + (D.d * (1-D.c) + (-1))) = 0)
    (h5 : f 45 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (-1))) = 0)
    : False := by
  apply g33p9check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := f)).finish (by decide) h3
  · exact (((D.rep_mat.add D.rep_mI.neg).init (f := f)).step D.rep_me (hf 13)).finish (by decide) h2
  · exact ((((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := f)).step D.rep_mt (hf 8)).step D.rep_mc (hf 11)).finish (by decide) h1
  · exact ((((D.rep_mdt.add D.rep_mI.neg).init (f := f)).step D.rep_mb (hf 30)).step D.rep_ma (hf 33)).finish (by decide) h4
  · exact ((((D.rep_mce.add D.rep_mI.neg).init (f := f)).step D.rep_mb (hf 42)).step D.rep_ma (hf 45)).finish (by decide) h5

end Letac.Grid
