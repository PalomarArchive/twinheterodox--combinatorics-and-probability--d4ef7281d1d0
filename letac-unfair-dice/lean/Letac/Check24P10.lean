module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place33P5

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g24p10r2 : List Pick := (append 13 md [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])])
def g24p10r3 : List Pick := (append 19 md [((Quad.plus mce (Quad.plus mat (Quad.opposite mI))),[])])
def g24p10r1 : List Pick := (append 11 mc (append 9 mt [((Quad.plus mad (Quad.opposite mI)),[])]))
def g24p10r4 : List Pick := (append 34 ma (append 30 mb [((Quad.plus mcd (Quad.opposite mI)),[])]))
def g24p10r0 : List Pick := (append 5 mcL (append 3 mtL (append 1 mdL [((Quad.plus mabL (Quad.opposite mIL)),[])])))
def g24p10r5 : List Pick := (append 46 maH (append 43 mdH (append 42 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])])))

def g24p10rules : Rules := [[11, 19]]

private def g24p10tree : Tree :=
  .split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.leaf 412316885252,.leaf 369657185077952811139242180423154023966317765529,.leaf 274877931920],.split [.leaf 24580,.leaf 6177873198606030597231681579342642183368511416233378583,.split [.leaf 24579,.leaf 116056885834720896798966871,.leaf 412316885251,.split [.leaf 24577,.leaf 6917529306813981194,.leaf 412316877057,.leaf 0,.leaf 1947111401739671588966564540474752,.leaf 16388,.leaf 274877932045,.leaf 16397],.leaf 6917529445326668417,.leaf 274877932045,.leaf 16388,.leaf 16397],.leaf 274877931777],.leaf 16397]]]

private theorem g24p10check : Refuted g24p10rules [g24p10r2,g24p10r3,g24p10r1,g24p10r4,g24p10r0,g24p10r5] :=
  Grid.certified _ _ g24p10tree (by decide +kernel)

theorem g24p10 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g24p10rules)
    (h2 : f 13 * D.d + (D.c * (1-D.a) + (D.a * D.e + (-1))) = 0)
    (h3 : f 19 * D.d + (D.c * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h1 : f 11 * D.c + (f 9 * (1-D.c) + (D.a * D.d + (-1))) = 0)
    (h4 : f 34 * D.a + (f 30 * (1-D.a) + (D.c * D.d + (-1))) = 0)
    (h0 : f 5 * D.c + (f 3 * (1-D.c) + (f 1 * D.d + (D.a * (1-D.a) + (-1)))) = 0)
    (h5 : f 46 * D.a + (f 43 * D.d + (f 42 * (1-D.a) + (D.c * (1-D.c) + (-1)))) = 0)
    : False := by
  apply g24p10check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := f)).step D.rep_md (hf 13)).finish (by decide) h2
  · exact (((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := f)).step D.rep_md (hf 19)).finish (by decide) h3
  · exact ((((D.rep_mad.add D.rep_mI.neg).init (f := f)).step D.rep_mt (hf 9)).step D.rep_mc (hf 11)).finish (by decide) h1
  · exact ((((D.rep_mcd.add D.rep_mI.neg).init (f := f)).step D.rep_mb (hf 30)).step D.rep_ma (hf 34)).finish (by decide) h4
  · exact (((((D.rep_mabL.add D.rep_mIL.neg).init (f := f)).step D.rep_mdL (hf 1)).step D.rep_mtL (hf 3)).step D.rep_mcL (hf 5)).finish (by decide) h0
  · exact (((((D.rep_mctH.add D.rep_mIH.neg).init (f := f)).step D.rep_mbH (hf 42)).step D.rep_mdH (hf 43)).step D.rep_maH (hf 46)).finish (by decide) h5

end Letac.Grid
