module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P85

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p177r2 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.plus mag (Quad.opposite mI)))),[])]
def w34p177r3 : List Pick := [((Quad.plus mce (Quad.plus mdg (Quad.plus mat (Quad.opposite mI)))),[])]
def w34p177r1 : List Pick := (choose 13 mc (choose 10 mt [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p177r4 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p177r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))
def w34p177r5 : List Pick := (choose 82 mdH (choose 81 maH (choose 78 meH (choose 77 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])]))))

def w34p177rules : Rules := [[5, 20], [98, 157], [4, 7, 11, 13, 20, 27, 98, 107, 155, 156, 163, 165], [4, 7, 11, 13, 20, 27, 98, 107, 154, 156, 163, 165], [20, 162], [107, 164], [4, 6, 11, 13, 20, 27, 98, 107, 155, 156, 163, 165], [6, 162], [10, 27], [12, 98], [20, 106], [26, 98], [11, 26], [4, 21], [106, 165], [99, 156], [26, 154], [6, 106], [12, 154]]

private def w34p177tree : Tree :=
  .split [.split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 0,.split [.leaf 2,.leaf 2,.leaf 4,.leaf 6,.leaf 2,.leaf 2,.leaf 8,.leaf 8,.leaf 2,.leaf 2,.leaf 10,.leaf 10,.leaf 2,.leaf 2,.leaf 10,.leaf 10],.leaf 0,.split [.leaf 2,.leaf 2,.leaf 12,.leaf 24519930138191955878910101063190786414002052057780032629,.leaf 2,.leaf 2,.leaf 14,.leaf 14,.leaf 2,.leaf 2,.leaf 10,.leaf 10,.leaf 2,.leaf 2,.leaf 10,.leaf 10],.leaf 0,.leaf 16,.leaf 0,.leaf 16,.leaf 0,.leaf 18,.leaf 0,.leaf 18,.leaf 0,.leaf 16,.leaf 0,.leaf 16],.leaf 20,.leaf 20],.split [.leaf 98313,.leaf 22,.split [.leaf 24,.leaf 26,.leaf 24,.leaf 26,.split [.leaf 28,.leaf 28,.leaf 30,.leaf 30,.leaf 28,.leaf 28,.leaf 30,.leaf 30,.leaf 24615711817410884937723329290251891024261864321607374127,.leaf 32,.leaf 30,.leaf 30,.leaf 1099511727115,.leaf 32,.leaf 30,.leaf 30],.leaf 26,.leaf 34,.leaf 26,.leaf 24,.leaf 26,.leaf 24,.leaf 26,.split [.leaf 28,.leaf 28,.leaf 30,.leaf 30,.leaf 28,.leaf 28,.leaf 30,.leaf 30,.leaf 1649267508239,.leaf 36,.leaf 30,.leaf 30,.leaf 310693954520051062413563165,.leaf 36,.leaf 30,.leaf 30],.leaf 26,.leaf 34,.leaf 26],.leaf 22],.leaf 65599]]]

private theorem w34p177check : Rejected w34p177rules [w34p177r2,w34p177r3,w34p177r1,w34p177r4,w34p177r0,w34p177r5] :=
  certify _ _ w34p177tree (by decide +kernel)

theorem w34p177 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p177rules)
    (h2 : D.c * (1-D.a) + (D.d * D.e + (D.a * D.g + (-1))) = 0)
    (h3 : D.c * D.e + (D.d * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h4 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (D.a * (1-D.a) + (-1))))) = 0)
    (h5 : f 82 * D.d + (f 81 * D.a + (f 78 * D.e + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1))))) = 0)
    : False := by
  apply w34p177check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mcb.add (D.rep_mde.add (D.rep_mag.add D.rep_mI.neg))).init (f := literal f)) (by decide) h2
  · exact finish ((D.rep_mce.add (D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg))).init (f := literal f)) (by decide) h3
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_meH (hf 78)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h5

end Letac.Wide
