module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P133

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p95r1 : List Pick := (choose 13 mc (choose 10 mt [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p95r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p95r3 : List Pick := (choose 26 md (choose 22 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])]))
def w34p95r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL [((Quad.plus mabL (Quad.opposite mIL)),[])])))
def w34p95r4 : List Pick := (choose 48 mc (choose 45 mt (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])])))
def w34p95r5 : List Pick := (choose 53 ma (choose 51 mg (choose 49 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))

def w34p95rules : Rules := [[20, 52], [10, 44], [12, 44], [40, 44], [26, 44], [34, 52], [52, 90], [26, 84, 96], [10, 84], [6, 10, 52], [12, 98], [45, 102]]

private def w34p95tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 98313,.leaf 1099511727149,.leaf 0,.leaf 0],.split [.leaf 98313,.split [.leaf 98311,.split [.leaf 98313,.leaf 635555233403904046392703231415668417809039393446739046692827908089995175637723721195963879451,.leaf 1467210758770163565508502433927724705164791189565,.leaf 1099511727201,.leaf 85819752514996744280371227677871731882585861390017302811,.leaf 5212579732366040436064295015485467,.leaf 65635,.leaf 65635],.leaf 2,.leaf 2,.leaf 4,.leaf 4,.leaf 2,.leaf 2],.leaf 0,.leaf 0],.split [.leaf 98313,.leaf 6,.leaf 0,.leaf 0],.leaf 65671],.split [.split [.leaf 98313,.leaf 8,.leaf 1099511727131,.leaf 8],.split [.leaf 98313,.leaf 8,.leaf 10,.leaf 8],.split [.leaf 98313,.leaf 8,.split [.leaf 98311,.split [.leaf 98313,.leaf 88133140861533638109805136080177526313041,.leaf 12,.leaf 12,.leaf 7829010571237087618124583322847259,.leaf 14,.leaf 12,.leaf 12],.split [.leaf 98313,.leaf 16,.leaf 12,.leaf 16,.leaf 10406540237879424965428801820427559200098031311033902742991225783193975,.leaf 16,.leaf 12,.leaf 16],.leaf 18,.split [.leaf 98313,.leaf 310693963311077474911195199,.leaf 12,.leaf 12,.split [.leaf 98313,.leaf 20,.leaf 22,.leaf 22,.leaf 1649267542023,.leaf 20,.leaf 22,.leaf 22],.leaf 1099511727201,.leaf 12,.leaf 12],.leaf 65545,.split [.leaf 98313,.leaf 16,.leaf 12,.leaf 16,.leaf 1649267508251,.leaf 16,.leaf 12,.leaf 16],.leaf 18],.leaf 8],.leaf 65671],.leaf 65599]

private theorem w34p95check : Rejected w34p95rules [w34p95r1,w34p95r2,w34p95r3,w34p95r0,w34p95r4,w34p95r5] :=
  certify _ _ w34p95tree (by decide +kernel)

theorem w34p95 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p95rules)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 22 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (D.a * (1-D.a) + (-1)))) = 0)
    (h4 : f 48 * D.c + (f 45 * (1-D.c) + (f 42 * (1-D.a) + (D.d * D.g + (-1)))) = 0)
    (h5 : f 53 * D.a + (f 51 * D.g + (f 49 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    : False := by
  apply w34p95check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 22)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_mt (hf 45)) D.rep_mc (hf 48)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdt.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 51)) D.rep_ma (hf 53)) (by decide) h5

end Letac.Wide
