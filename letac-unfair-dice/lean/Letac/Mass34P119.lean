module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place24P5

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p119r1 : List Pick := (choose 9 mg [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])])
def w34p119r2 : List Pick := (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])])
def w34p119r3 : List Pick := (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])]))
def w34p119r5 : List Pick := (choose 46 ma (choose 42 mb [((Quad.plus mce (Quad.plus mdg (Quad.opposite mI))),[])]))
def w34p119r7 : List Pick := (choose 75 md (choose 74 ma (choose 70 mb [((Quad.plus mcg (Quad.opposite mI)),[])])))

def w34p119rules : Rules := [[18, 148], [93, 150], [18, 92]]

private def w34p119tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 98313,.leaf 465436458998377972418808109,.split [.leaf 1649267510353,.split [.leaf 98313,.leaf 464227542978596166762041389,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 4,.leaf 4],.leaf 1099511727221],.split [.leaf 98313,.split [.leaf 1649267510353,.split [.leaf 98313,.leaf 2197961577435615024610190107781027600580713976331,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 4,.leaf 4],.split [.leaf 1649267510353,.split [.leaf 98313,.leaf 27670117794191577133,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 4,.leaf 4],.leaf 310693954087705438056450093]]]

private theorem w34p119check : Rejected w34p119rules [w34p119r1,w34p119r2,w34p119r3,w34p119r5,w34p119r7] :=
  certify _ _ w34p119tree (by decide +kernel)

theorem w34p119 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p119rules)
    (h1 : f 9 * D.g + (D.c * (1-D.a) + (D.a * D.e + (-1))) = 0)
    (h2 : f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1))) = 0)
    (h3 : f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h5 : f 46 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (D.d * D.g + (-1)))) = 0)
    (h7 : f 75 * D.d + (f 74 * D.a + (f 70 * (1-D.a) + (D.c * D.g + (-1)))) = 0)
    : False := by
  apply w34p119check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 9)) (by decide) h1
  · exact finish (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdg.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 42)) D.rep_ma (hf 46)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 70)) D.rep_ma (hf 74)) D.rep_md (hf 75)) (by decide) h7

end Letac.Wide
