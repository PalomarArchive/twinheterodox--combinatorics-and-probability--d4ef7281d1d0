module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P156

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p124r3 : List Pick := (choose 23 mg [((Quad.plus mde (Quad.plus mat (Quad.opposite mI))),[])])
def w34p124r1 : List Pick := (choose 12 md (choose 9 mg [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p124r5 : List Pick := (choose 46 ma (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])]))
def w34p124r2 : List Pick := (choose 20 mc (choose 19 md (choose 17 mt [((Quad.plus mag (Quad.opposite mI)),[])])))
def w34p124r7 : List Pick := (choose 75 md (choose 74 ma (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))

def w34p124rules : Rules := [[18, 148], [18, 150], [25, 40], [18, 92], [24, 84], [24, 41], [24, 140, 150], [18, 24], [38, 46], [24, 46]]

private def w34p124tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 27670117227255924817,.split [.leaf 98313,.split [.leaf 98313,.leaf 6576757458504178087442676011448065865106099245101,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 6576757458504178087442676011448065865106099245101,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 1099511729251,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 6,.leaf 6],.split [.leaf 27670117227255924763,.leaf 8,.split [.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 218461308120876459469725573322903080242221,.leaf 65617,.split [.leaf 98313,.leaf 2197961577435612387897114509475100584270402523163,.leaf 7849292980840730065175965438414343,.leaf 65617,.leaf 131008719053006910556373077898588932116513,.leaf 12,.leaf 18446745800286507107,.leaf 12],.leaf 65635],.leaf 8],.leaf 14],.split [.leaf 98313,.split [.leaf 1649267508305,.split [.leaf 98313,.split [.leaf 98313,.leaf 1649267541001,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 0,.leaf 0],.leaf 16,.leaf 16,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 6,.leaf 6],.leaf 18,.leaf 14]]

private theorem w34p124check : Rejected w34p124rules [w34p124r3,w34p124r1,w34p124r5,w34p124r2,w34p124r7] :=
  certify _ _ w34p124tree (by decide +kernel)

theorem w34p124 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p124rules)
    (h3 : f 23 * D.g + (D.d * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h1 : f 12 * D.d + (f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h5 : f 46 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 19 * D.d + (f 17 * (1-D.c) + (D.a * D.g + (-1)))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    : False := by
  apply w34p124check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mde.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 23)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) D.rep_md (hf 12)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) D.rep_ma (hf 46)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mag.add D.rep_mI.neg).init (f := literal f)) D.rep_mt (hf 17)) D.rep_md (hf 19)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7

end Letac.Wide
