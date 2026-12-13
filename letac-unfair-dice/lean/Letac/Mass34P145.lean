module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P119

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p145r4 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])]
def w34p145r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mdb (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p145r3 : List Pick := (choose 26 md (choose 23 mg [((Quad.plus mat (Quad.opposite mI)),[])]))
def w34p145r6 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p145r1 : List Pick := (choose 13 mc (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])])))

def w34p145rules : Rules := [[34, 106], [34, 52], [40, 98], [20, 106]]

private def w34p145tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 1099511729173,.leaf 0,.leaf 0],.leaf 2,.leaf 2],.split [.leaf 98313,.split [.leaf 98313,.leaf 4,.leaf 5212579738410642152251723656301595,.leaf 4],.split [.leaf 98313,.leaf 4,.leaf 5192297327598064806328343896100469,.leaf 4],.split [.leaf 98313,.leaf 4,.split [.leaf 98313,.leaf 27670117244435795995,.leaf 6,.leaf 6,.leaf 465436459358665427212406883,.leaf 465436459358665427212406811,.leaf 6,.leaf 6],.leaf 4]],.leaf 1099511727203]]

private theorem w34p145check : Rejected w34p145rules [w34p145r4,w34p145r2,w34p145r3,w34p145r6,w34p145r1] :=
  certify _ _ w34p145tree (by decide +kernel)

theorem w34p145 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p145rules)
    (h4 : D.c * (1-D.a) + (D.d * D.e + (-1)) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.g + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h6 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1)))) = 0)
    : False := by
  apply w34p145check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := literal f)) (by decide) h4
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1

end Letac.Wide
