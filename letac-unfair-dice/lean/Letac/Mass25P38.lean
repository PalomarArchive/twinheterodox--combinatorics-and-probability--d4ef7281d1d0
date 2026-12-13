module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P192

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w25p38r2 : List Pick := (choose 15 md [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])])
def w25p38r3 : List Pick := (choose 22 md [((Quad.plus mce (Quad.plus mag (Quad.opposite mI))),[])])
def w25p38r4 : List Pick := (choose 29 md [((Quad.plus mcg (Quad.plus mat (Quad.opposite mI))),[])])
def w25p38r0 : List Pick := (choose 6 mcL (choose 4 mtL (choose 1 mdL [((Quad.plus mabL (Quad.opposite mIL)),[])])))
def w25p38r1 : List Pick := (choose 13 mc (choose 11 mt (choose 9 me [((Quad.plus mad (Quad.opposite mI)),[])])))
def w25p38r5 : List Pick := (choose 47 ma (choose 45 mg (choose 42 mb [((Quad.plus mcd (Quad.opposite mI)),[])])))
def w25p38r6 : List Pick := (choose 68 maH (choose 64 mdH (choose 63 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])])))

def w25p38rules : Rules := [[18, 91], [8, 136], [2, 94], [26, 30], [12, 30, 58], [2, 12, 30], [30, 94], [19, 90], [12, 30, 44]]

private def w25p38tree : Tree :=
  .split [.leaf 98313,.split [.split [.leaf 98313,.split [.leaf 98311,.leaf 773712543288339904812092425,.leaf 1649267542025,.split [.leaf 98313,.split [.leaf 0,.leaf 0,.split [.leaf 98307,.leaf 1649267545097,.leaf 773712544153031084806838281,.leaf 10352620146891732460923485577130590918281806753253756068698480378451983,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 232941127426922426284774341406136235355270550919623115699946587038779585926735,.leaf 0,.leaf 0,.leaf 4,.leaf 4],.leaf 464227533466993208294738971,.leaf 87792855857899453589475885300891250756673,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 8,.leaf 10,.leaf 8,.leaf 10]],.split [.leaf 98313,.split [.leaf 98311,.leaf 464227542762422800532704559,.split [.leaf 98313,.split [.leaf 0,.leaf 0,.split [.leaf 98307,.leaf 27670117785601674255,.leaf 9499761123810159240997225164176243045715016815667,.leaf 10379579878229160650084036810610006326900898486792469300249572096972825,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 24615711874500836882666990365597973613108183497221150293,.leaf 0,.leaf 0,.leaf 12,.leaf 12],.split [.leaf 98313,.leaf 1649267542027,.leaf 14,.leaf 14,.leaf 12,.leaf 12,.leaf 14,.leaf 14],.leaf 18446745740156964141,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.split [.leaf 98313,.split [.leaf 0,.leaf 0,.leaf 1373439827314661536379496745742708249892648507408231853969335113666574364699364951134683142014702613,.leaf 87792858474330292460532434848992899174421,.leaf 0,.leaf 0,.leaf 4,.leaf 4],.leaf 1649267508251,.split [.leaf 0,.leaf 0,.split [.leaf 98307,.leaf 17281326842083945884496637228507735860907638606354254131674695103289391,.leaf 465436468221749480992607271,.leaf 65312475704569618736064200794156320846495123355831940544876130047668763871000352581380184085,.leaf 2,.leaf 2,.leaf 2,.leaf 2],.leaf 24711492794423994102476972989439600001974842867054646805,.leaf 0,.leaf 0,.leaf 4,.leaf 4],.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 16,.leaf 10,.leaf 16,.leaf 10]]]]

private theorem w25p38check : Rejected w25p38rules [w25p38r2,w25p38r3,w25p38r4,w25p38r0,w25p38r1,w25p38r5,w25p38r6] :=
  certify _ _ w25p38tree (by decide +kernel)

theorem w25p38 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w25p38rules)
    (h2 : f 15 * D.d + (D.c * (1-D.a) + (D.a * D.e + (-1))) = 0)
    (h3 : f 22 * D.d + (D.c * D.e + (D.a * D.g + (-1))) = 0)
    (h4 : f 29 * D.d + (D.c * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h0 : f 6 * D.c + (f 4 * (1-D.c) + (f 1 * D.d + (D.a * (1-D.a) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 11 * (1-D.c) + (f 9 * D.e + (D.a * D.d + (-1)))) = 0)
    (h5 : f 47 * D.a + (f 45 * D.g + (f 42 * (1-D.a) + (D.c * D.d + (-1)))) = 0)
    (h6 : f 68 * D.a + (f 64 * D.d + (f 63 * (1-D.a) + (D.c * (1-D.c) + (-1)))) = 0)
    : False := by
  apply w25p38check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice ((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 15)) (by decide) h2
  · exact finish (addChoice ((D.rep_mce.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 22)) (by decide) h3
  · exact finish (addChoice ((D.rep_mcg.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_md (hf 29)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mdL (hf 1)) D.rep_mtL (hf 4)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mad.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 9)) D.rep_mt (hf 11)) D.rep_mc (hf 13)) (by decide) h1
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcd.add D.rep_mI.neg).init (f := literal f)) D.rep_mb (hf 42)) D.rep_mg (hf 45)) D.rep_ma (hf 47)) (by decide) h5
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 63)) D.rep_mdH (hf 64)) D.rep_maH (hf 68)) (by decide) h6

end Letac.Wide
