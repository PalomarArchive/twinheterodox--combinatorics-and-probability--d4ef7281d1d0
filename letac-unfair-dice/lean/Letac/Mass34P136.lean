module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P186

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p136r4 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])]
def w34p136r3 : List Pick := (choose 22 me [((Quad.plus mdg (Quad.plus mat (Quad.opposite mI))),[])])
def w34p136r7 : List Pick := (choose 74 ma (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])]))
def w34p136r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt [((Quad.plus mae (Quad.opposite mI)),[])])))
def w34p136r2 : List Pick := (choose 20 mc (choose 17 mt (choose 15 me [((Quad.plus mdb (Quad.plus mag (Quad.opposite mI))),[])])))

def w34p136rules : Rules := [[24, 140], [26, 140], [30, 148], [34, 148], [24, 44]]

private def w34p136tree : Tree :=
  .split [.split [.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267541001,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98313,.leaf 4,.leaf 6,.leaf 4,.leaf 24711492794424078832783719872434082747497691903806312529,.leaf 4,.leaf 6,.leaf 4],.leaf 10384594187341827477846575701724443,.leaf 309485038212039902807297307,.split [.leaf 98313,.leaf 4,.leaf 6,.leaf 4,.leaf 1957846167086696185590344321181247615137644767367934229905361304726183759417620729901,.leaf 4,.leaf 6,.leaf 4],.leaf 18446745757336833325,.leaf 1099511729179,.leaf 65599],.leaf 18446745748746897489],.split [.leaf 98313,.split [.leaf 98313,.leaf 2203670568206438823569611297910690651400122240009,.leaf 8,.leaf 8,.leaf 2,.leaf 2,.leaf 8,.leaf 8],.split [.leaf 98313,.leaf 466645394329594490614090797,.leaf 8,.leaf 8,.split [.leaf 98313,.leaf 4,.leaf 6,.leaf 4,.leaf 5192297332433768300959651298644067,.leaf 4,.leaf 6,.leaf 4],.leaf 1099511729455,.leaf 8,.leaf 8],.leaf 65617]]]

private theorem w34p136check : Rejected w34p136rules [w34p136r4,w34p136r3,w34p136r7,w34p136r1,w34p136r2] :=
  certify _ _ w34p136tree (by decide +kernel)

theorem w34p136 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p136rules)
    (h4 : D.c * (1-D.a) + (D.d * D.e + (-1)) = 0)
    (h3 : f 22 * D.e + (D.d * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h7 : f 74 * D.a + (f 70 * (1-D.a) + (D.c * D.g + (-1))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (D.a * D.e + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (f 15 * D.e + (D.d * (1-D.a) + (D.a * D.g + (-1))))) = 0)
    : False := by
  apply w34p136check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) (by decide) h4
  · exact finish (addChoice ((D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_ma (hf 74)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 15)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2

end Letac.Wide
