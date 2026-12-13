module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P27

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p105r2 : List Pick := [((Quad.plus mce (Quad.plus mag (Quad.opposite mI))),[])]
def w34p105r1 : List Pick := (choose 13 mc (choose 10 mt [((Quad.plus mdb (Quad.plus mae (Quad.opposite mI))),[])]))
def w34p105r6 : List Pick := (choose 53 ma (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])]))
def w34p105r3 : List Pick := (choose 26 md (choose 23 mg (choose 22 me [((Quad.plus mat (Quad.opposite mI)),[])])))
def w34p105r7 : List Pick := (choose 61 md (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])])))
def w34p105r4 : List Pick := (choose 41 mc (choose 39 ma (choose 38 mt (choose 35 mb [((Quad.plus mde (Quad.opposite mI)),[])]))))
def w34p105r5 : List Pick := (choose 48 mc (choose 46 ma (choose 45 mt (choose 42 mb [((Quad.plus mdg (Quad.opposite mI)),[])]))))
def w34p105r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL (choose 1 meL [((Quad.plus mabL (Quad.opposite mIL)),[])])))))
def w34p105r8 : List Pick := (choose 82 mdH (choose 81 maH (choose 79 mgH (choose 78 meH (choose 77 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])])))))

def w34p105rules : Rules := [[47, 114], [3, 116], [44, 159], [2, 5, 7, 11, 13, 20, 27, 44, 47, 53, 70, 76, 79, 83, 84, 90, 93, 97, 98, 107, 115, 116, 123, 155, 157, 158, 163, 165], [20, 162], [20, 164], [10, 70], [12, 84], [92, 116], [79, 96], [44, 78], [44, 82], [98, 122], [46, 115], [2, 117], [3, 4, 7, 11, 13, 20, 27, 45, 46, 53, 70, 76, 79, 83, 84, 90, 93, 97, 98, 107, 114, 117, 123, 155, 156, 159, 163, 165], [45, 158], [46, 92], [46, 78], [46, 82], [20, 52], [20, 106], [26, 98]]

private def w34p105tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.leaf 0,.split [.leaf 98313,.leaf 311902889130692104085900309,.leaf 464227542978595638481063963,.split [.leaf 98313,.leaf 27670117227255925769,.leaf 310693963311077509270934553,.split [.leaf 2,.split [.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 6,.leaf 309485038644383929436577801,.leaf 618970047601038342152691721,.leaf 1099511734389,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 4,.leaf 4,.leaf 4,.leaf 4,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 2,.leaf 18446745791696575569,.leaf 2,.leaf 1099511730185,.leaf 2,.leaf 1099511733365,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 14,.leaf 2,.leaf 14,.leaf 2,.leaf 14,.leaf 2,.leaf 14,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 12,.leaf 2,.leaf 12],.leaf 16,.leaf 16,.leaf 16,.leaf 16,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 22,.leaf 22,.leaf 22,.leaf 22,.leaf 20,.leaf 20,.leaf 20,.leaf 20],.leaf 0,.leaf 24,.leaf 0,.leaf 24,.leaf 0],.split [.leaf 26,.split [.leaf 98313,.leaf 826627096975409820976043806389159157841833228205509019382795594860238729022230320162103072699552795,.leaf 61299823136100259430852277779791610247065601864502480923,.split [.leaf 98313,.leaf 6806930078422641726967987402408039588207832828195141453276775419016033236305431335999,.leaf 27670117227255924745,.split [.leaf 98311,.leaf 28,.split [.leaf 98307,.leaf 1649267548169,.leaf 30,.leaf 309485038644383929436577801,.leaf 32,.leaf 32,.leaf 32,.leaf 32,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 32,.leaf 32,.leaf 32,.leaf 32,.leaf 10,.leaf 10,.leaf 10,.leaf 10,.leaf 32,.leaf 32,.leaf 32,.leaf 32,.leaf 8,.leaf 8,.leaf 8,.leaf 8,.leaf 32,.leaf 32,.leaf 32,.leaf 32],.leaf 28,.leaf 1649267547145,.leaf 28,.leaf 1099511730185,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 14,.leaf 28,.leaf 14,.leaf 28,.leaf 14,.leaf 28,.leaf 14,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28,.leaf 12,.leaf 28],.leaf 34,.leaf 34,.leaf 34,.leaf 34,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 36,.leaf 36,.leaf 36,.leaf 36,.leaf 38,.leaf 38,.leaf 38,.leaf 38,.leaf 36,.leaf 36,.leaf 36,.leaf 36],.leaf 26,.leaf 1099511730293,.leaf 26,.leaf 24,.leaf 26,.leaf 24],.leaf 1099511729269,.leaf 40,.leaf 40,.leaf 40,.leaf 40],.leaf 42,.leaf 42],.split [.leaf 98313,.leaf 44,.leaf 310693954520051028053821725,.leaf 44],.leaf 1099511727131]]

private theorem w34p105check : Rejected w34p105rules [w34p105r2,w34p105r1,w34p105r6,w34p105r3,w34p105r7,w34p105r4,w34p105r5,w34p105r0,w34p105r8] :=
  certify _ _ w34p105tree (by decide +kernel)

theorem w34p105 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p105rules)
    (h2 : D.c * D.e + (D.a * D.g + (-1)) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (f 22 * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h7 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    (h4 : f 41 * D.c + (f 39 * D.a + (f 38 * (1-D.c) + (f 35 * (1-D.a) + (D.d * D.e + (-1))))) = 0)
    (h5 : f 48 * D.c + (f 46 * D.a + (f 45 * (1-D.c) + (f 42 * (1-D.a) + (D.d * D.g + (-1))))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (f 1 * D.e + (D.a * (1-D.a) + (-1)))))) = 0)
    (h8 : f 82 * D.d + (f 81 * D.a + (f 79 * D.g + (f 78 * D.e + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1)))))) = 0)
    : False := by
  apply w34p105check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mat.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 22)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mde.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 35)) D.rep_mt (hf 38)) D.rep_ma (hf 39)) D.rep_mc (hf 41)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mdg.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_mt (hf 45)) D.rep_ma (hf 46)) D.rep_mc (hf 48)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 1)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_meH (hf 78)) D.rep_mgH (hf 79)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h8

end Letac.Wide
