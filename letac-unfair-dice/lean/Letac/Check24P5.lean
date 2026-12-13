module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P109

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g24p5r3 : List Pick := (append 19 md [((Quad.plus mce (Quad.plus mat (Quad.opposite mI))),[])])
def g24p5r1 : List Pick := (append 11 mc (append 9 mt [((Quad.plus mad (Quad.opposite mI)),[])]))
def g24p5r4 : List Pick := (append 26 me (append 25 md [((Quad.plus mcb (Quad.opposite mI)),[])]))
def g24p5r0 : List Pick := (append 5 mcL (append 3 mtL (append 1 mdL [((Quad.plus mabL (Quad.opposite mIL)),[])])))
def g24p5r2 : List Pick := (append 17 mc (append 15 mt (append 13 md [((Quad.plus mae (Quad.opposite mI)),[])])))
def g24p5r5 : List Pick := (append 34 ma (append 32 me (append 30 mb [((Quad.plus mcd (Quad.opposite mI)),[])])))
def g24p5r6 : List Pick := (append 46 maH (append 44 meH (append 43 mdH (append 42 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])]))))

def g24p5rules : Rules := []

private def g24p5tree : Tree :=
  .split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.leaf 6917529444252926486,.split [.leaf 24579,.leaf 6917529444252926725,.leaf 21778073460475117096894134895970575467335,.leaf 274877932045,.leaf 412316885507,.split [.leaf 24580,.leaf 6917529448547894276,.leaf 32837250360052563446948462917395178079301,.leaf 274877932319,.leaf 6917529452842861581,.leaf 4611686440407950340,.leaf 16406,.leaf 16415],.leaf 16388,.leaf 16397],.split [.leaf 24579,.leaf 6917529449621635863,.leaf 21948214613511932330827760213449613796167,.leaf 274877932045,.leaf 16140901343668773406,.split [.leaf 24580,.leaf 412316877333,.leaf 369657185248093964176097006672705991490416952344,.leaf 274877932319,.leaf 6917529311108948766,.leaf 6177873197178762062231412039680814205531588436498072601,.leaf 16406,.leaf 16415],.leaf 16388,.leaf 16397]],.split [.leaf 24580,.split [.leaf 24579,.leaf 116056883384762838022112021,.leaf 412316885507,.split [.leaf 24580,.leaf 116056883366748435217663169,.leaf 6917529306813981188,.leaf 548063136117444436934207098664532457965112820801,.split [.leaf 24580,.leaf 6201818441432027443536970590426416172252614596791125002,.leaf 12254045273638036134953471159456711427701262705997436498587040728361758895962594229675394306,.leaf 1826877123312235731483810144101254493484705965471,.leaf 116056883438806033550558346,.leaf 16397,.leaf 2601219341153352766175391732802966,.leaf 16415],.leaf 274877932319,.leaf 16406,.leaf 16415],.split [.leaf 24580,.leaf 141557469202652643224891945612741898748949,.leaf 412316885251,.split [.leaf 24580,.split [.leaf 24577,.leaf 412316886273,.leaf 412316877331,.leaf 274877932548,.leaf 3245185656267930615439960964105729,.leaf 102844044123329970927551046494837017746074416774063000209352214,.leaf 8627183038742662077939484437041015306321386203855594550796558931158556,.leaf 274877931807,.leaf 6917529311108949011,.leaf 16388,.leaf 77371259553009713708811850,.leaf 16397,.leaf 102844044123330157896997940270952067008035170646020960964093459,.leaf 16406,.leaf 4611686452219111062,.leaf 16415],.leaf 43535114264294375181845060424803864944313158595587503483087265536620539970817,.leaf 1096126271894605807204455629056069312902099690902,.leaf 9266809521736557807830071684609025422144627217744815443,.leaf 16397,.leaf 77371259516980913468630422,.leaf 16415],.leaf 548063136117444436934207098664532457965112820801,.leaf 274877932319,.leaf 16406,.leaf 16415],.leaf 274877932045,.leaf 16388,.leaf 16397],.split [.leaf 24579,.leaf 6917529444252926725,.leaf 412316885507,.split [.leaf 24580,.leaf 6917529448547894276,.leaf 6917529452842861581,.leaf 2601635110490130095277985234525686910283723705885333307314309745935362,.leaf 29287259547401506695005530240090314252720671092142471267918812025938413372418,.leaf 274877932319,.leaf 16406,.leaf 16415],.leaf 77975722408773819882816320,.leaf 274877932045,.leaf 16388,.leaf 16397],.split [.leaf 24579,.leaf 116056883384762838022112022,.leaf 412316885507,.split [.leaf 24580,.leaf 412316877333,.leaf 6917529311108948766,.leaf 28948024937923953354065526429498155385806692341472662902155222519945596265491,.leaf 77673495439455387155186197,.leaf 274877932319,.leaf 16406,.leaf 16415],.leaf 6917529306813981461,.leaf 274877932045,.leaf 16388,.leaf 16397]],.leaf 16397]]

private theorem g24p5check : Refuted g24p5rules [g24p5r3,g24p5r1,g24p5r4,g24p5r0,g24p5r2,g24p5r5,g24p5r6] :=
  Grid.certified _ _ g24p5tree (by decide +kernel)

theorem g24p5 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g24p5rules)
    (h3 : f 19 * D.d + (D.c * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h1 : f 11 * D.c + (f 9 * (1-D.c) + (D.a * D.d + (-1))) = 0)
    (h4 : f 26 * D.e + (f 25 * D.d + (D.c * (1-D.a) + (-1))) = 0)
    (h0 : f 5 * D.c + (f 3 * (1-D.c) + (f 1 * D.d + (D.a * (1-D.a) + (-1)))) = 0)
    (h2 : f 17 * D.c + (f 15 * (1-D.c) + (f 13 * D.d + (D.a * D.e + (-1)))) = 0)
    (h5 : f 34 * D.a + (f 32 * D.e + (f 30 * (1-D.a) + (D.c * D.d + (-1)))) = 0)
    (h6 : f 46 * D.a + (f 44 * D.e + (f 43 * D.d + (f 42 * (1-D.a) + (D.c * (1-D.c) + (-1))))) = 0)
    : False := by
  apply g24p5check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := f)).step D.rep_md (hf 19)).finish (by decide) h3
  · exact ((((D.rep_mad.add D.rep_mI.neg).init (f := f)).step D.rep_mt (hf 9)).step D.rep_mc (hf 11)).finish (by decide) h1
  · exact ((((D.rep_mcb.add D.rep_mI.neg).init (f := f)).step D.rep_md (hf 25)).step D.rep_me (hf 26)).finish (by decide) h4
  · exact (((((D.rep_mabL.add D.rep_mIL.neg).init (f := f)).step D.rep_mdL (hf 1)).step D.rep_mtL (hf 3)).step D.rep_mcL (hf 5)).finish (by decide) h0
  · exact (((((D.rep_mae.add D.rep_mI.neg).init (f := f)).step D.rep_md (hf 13)).step D.rep_mt (hf 15)).step D.rep_mc (hf 17)).finish (by decide) h2
  · exact (((((D.rep_mcd.add D.rep_mI.neg).init (f := f)).step D.rep_mb (hf 30)).step D.rep_me (hf 32)).step D.rep_ma (hf 34)).finish (by decide) h5
  · exact ((((((D.rep_mctH.add D.rep_mIH.neg).init (f := f)).step D.rep_mbH (hf 42)).step D.rep_mdH (hf 43)).step D.rep_meH (hf 44)).step D.rep_maH (hf 46)).finish (by decide) h6

end Letac.Grid
