module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P100

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w25p34r1 : List Pick := (choose 9 me [((Quad.plus mcb (Quad.plus mad (Quad.opposite mI))),[])])
def w25p34r3 : List Pick := (choose 23 me [((Quad.plus mcd (Quad.plus mag (Quad.opposite mI))),[])])
def w25p34r4 : List Pick := (choose 30 me [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])])
def w25p34r0 : List Pick := (choose 6 mcL (choose 4 mtL (choose 2 meL [((Quad.plus mabL (Quad.opposite mIL)),[])])))
def w25p34r2 : List Pick := (choose 20 mc (choose 18 mt (choose 15 md [((Quad.plus mae (Quad.opposite mI)),[])])))
def w25p34r5 : List Pick := (choose 54 ma (choose 52 mg (choose 49 mb [((Quad.plus mce (Quad.opposite mI)),[])])))
def w25p34r6 : List Pick := (choose 68 maH (choose 65 meH (choose 63 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])])))

def w25p34rules : Rules := [[30, 105], [8, 136], [4, 108], [18, 40], [12, 18, 60], [4, 12, 18], [18, 108], [31, 104], [12, 18, 46]]

private def w25p34tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 98313,.split [.leaf 98311,.leaf 773712543288339904812092425,.leaf 1649267542025,.split [.leaf 98313,.split [.leaf 0,.leaf 0,.split [.leaf 98307,.leaf 1649267545097,.leaf 464227534043453994957902851,.leaf 1093097538486502288356016847192369593427055776772551760423680757281304416870378032056748995832378747931499498344246692828313104155154485,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 412983114729141558762822275502428817479591310840931535577749007,.leaf 0,.leaf 0,.leaf 4,.leaf 4],.leaf 27670117244435794989,.leaf 87792855857899453589475885300891250756673,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 8,.leaf 10,.leaf 8,.leaf 10]],.split [.leaf 98313,.split [.leaf 98311,.leaf 464227542762422800532704541,.split [.leaf 98313,.split [.leaf 0,.leaf 0,.split [.leaf 98307,.leaf 27670117785601674255,.leaf 9499761123810159240997225164176243045715016815649,.leaf 2462793182787115748866382923677748448806198169874944641038832800127857333501847609803975688796346411,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 24615711874500836882666990365597973613108183497221150293,.leaf 0,.leaf 0,.leaf 12,.leaf 12],.split [.leaf 98313,.leaf 1649267542027,.leaf 14,.leaf 14,.leaf 12,.leaf 12,.leaf 14,.leaf 14],.leaf 18446745740156964123,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.split [.leaf 98313,.split [.leaf 0,.leaf 0,.leaf 1373439827314661536379496745742708249892648507408231853969335113666574364699364951134683142014702631,.leaf 87792858474330292460532434848992899174439,.leaf 0,.leaf 0,.leaf 4,.leaf 4],.leaf 1649267508269,.split [.leaf 0,.leaf 0,.split [.leaf 98307,.leaf 1030047347669837381351227302668374053676634018736309553258960925,.leaf 465436468221749480992607253,.leaf 1640438158170539487320965278476469786244263847919687948055192675701031787856795826078963863809923081,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 24711492794423994102476972989439600001974842867054646823,.leaf 0,.leaf 0,.leaf 4,.leaf 4],.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 16,.leaf 10,.leaf 16,.leaf 10]]]]

private theorem w25p34check : Rejected w25p34rules [w25p34r1,w25p34r3,w25p34r4,w25p34r0,w25p34r2,w25p34r5,w25p34r6] :=
  certify _ _ w25p34tree (by decide +kernel)

theorem w25p34 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w25p34rules)
    (h1 : f 9 * D.e + (D.c * (1-D.a) + (D.a * D.d + (-1))) = 0)
    (h3 : f 23 * D.e + (D.c * D.d + (D.a * D.g + (-1))) = 0)
    (h4 : f 30 * D.e + (D.c * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h0 : f 6 * D.c + (f 4 * (1-D.c) + (f 2 * D.e + (D.a * (1-D.a) + (-1)))) = 0)
    (h2 : f 20 * D.c + (f 18 * (1-D.c) + (f 15 * D.d + (D.a * D.e + (-1)))) = 0)
    (h5 : f 54 * D.a + (f 52 * D.g + (f 49 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h6 : f 68 * D.a + (f 65 * D.e + (f 63 * (1-D.a) + (D.c * (1-D.c) + (-1)))) = 0)
    : False := by
  apply w25p34check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mad.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 9)) (by decide) h1
  · exact finish (addChoice ((D.rep_mcd.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 23)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_me (hf 30)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_meL (hf 2)) D.rep_mtL (hf 4)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_md (hf 15)) D.rep_mt (hf 18)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mce.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 49)) D.rep_mg (hf 52)) D.rep_ma (hf 54)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 63)) D.rep_meH (hf 65)) D.rep_maH (hf 68)) (by decide) h6

end Letac.Wide
