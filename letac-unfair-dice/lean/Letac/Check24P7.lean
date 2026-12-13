module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place33P1

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g24p7r1 : List Pick := (append 8 me [((Quad.plus mcb (Quad.plus mad (Quad.opposite mI))),[])])
def g24p7r3 : List Pick := (append 20 me [((Quad.plus mcd (Quad.plus mat (Quad.opposite mI))),[])])
def g24p7r2 : List Pick := (append 17 mc (append 15 mt [((Quad.plus mae (Quad.opposite mI)),[])]))
def g24p7r4 : List Pick := (append 40 ma (append 36 mb [((Quad.plus mce (Quad.opposite mI)),[])]))
def g24p7r0 : List Pick := (append 5 mcL (append 3 mtL (append 2 meL [((Quad.plus mabL (Quad.opposite mIL)),[])])))
def g24p7r5 : List Pick := (append 46 maH (append 44 meH (append 42 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])])))

def g24p7rules : Rules := [[2, 40]]

private def g24p7tree : Tree :=
  .split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.leaf 412316885252,.leaf 369657185077952811139242180423154023966317765520,.leaf 16406],.split [.leaf 24580,.leaf 6177873198606030597231681579342642183368511416233378574,.split [.leaf 24579,.leaf 116056885834720896798966862,.leaf 412316885251,.split [.leaf 24577,.leaf 412316885761,.leaf 412316877057,.leaf 0,.leaf 6917529312182690691,.leaf 16388,.leaf 274877932054,.leaf 16406],.leaf 6917529445326668417,.leaf 274877932054,.leaf 16388,.leaf 16406],.leaf 274877931777],.leaf 16406]]]

private theorem g24p7check : Refuted g24p7rules [g24p7r1,g24p7r3,g24p7r2,g24p7r4,g24p7r0,g24p7r5] :=
  Grid.certified _ _ g24p7tree (by decide +kernel)

theorem g24p7 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g24p7rules)
    (h1 : f 8 * D.e + (D.c * (1-D.a) + (D.a * D.d + (-1))) = 0)
    (h3 : f 20 * D.e + (D.c * D.d + (D.a * (1-D.c) + (-1))) = 0)
    (h2 : f 17 * D.c + (f 15 * (1-D.c) + (D.a * D.e + (-1))) = 0)
    (h4 : f 40 * D.a + (f 36 * (1-D.a) + (D.c * D.e + (-1))) = 0)
    (h0 : f 5 * D.c + (f 3 * (1-D.c) + (f 2 * D.e + (D.a * (1-D.a) + (-1)))) = 0)
    (h5 : f 46 * D.a + (f 44 * D.e + (f 42 * (1-D.a) + (D.c * (1-D.c) + (-1)))) = 0)
    : False := by
  apply g24p7check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (((D.rep_mcb.add (D.rep_mad.add D.rep_mI.neg)).init (f := f)).step D.rep_me (hf 8)).finish (by decide) h1
  · exact (((D.rep_mcd.add (D.rep_mat.add D.rep_mI.neg)).init (f := f)).step D.rep_me (hf 20)).finish (by decide) h3
  · exact ((((D.rep_mae.add D.rep_mI.neg).init (f := f)).step D.rep_mt (hf 15)).step D.rep_mc (hf 17)).finish (by decide) h2
  · exact ((((D.rep_mce.add D.rep_mI.neg).init (f := f)).step D.rep_mb (hf 36)).step D.rep_ma (hf 40)).finish (by decide) h4
  · exact (((((D.rep_mabL.add D.rep_mIL.neg).init (f := f)).step D.rep_meL (hf 2)).step D.rep_mtL (hf 3)).step D.rep_mcL (hf 5)).finish (by decide) h0
  · exact (((((D.rep_mctH.add D.rep_mIH.neg).init (f := f)).step D.rep_mbH (hf 42)).step D.rep_meH (hf 44)).step D.rep_maH (hf 46)).finish (by decide) h5

end Letac.Grid
