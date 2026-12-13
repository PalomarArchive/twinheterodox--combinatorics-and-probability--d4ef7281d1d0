module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P103

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g33p5r4 : List Pick := [((Quad.plus mcb (Quad.plus mde (Quad.opposite mI))),[])]
def g33p5r2 : List Pick := (append 16 md (append 13 me [((Quad.plus mat (Quad.opposite mI)),[])]))
def g33p5r1 : List Pick := (append 11 mc (append 10 md (append 8 mt [((Quad.plus mae (Quad.opposite mI)),[])])))
def g33p5r3 : List Pick := (append 23 mc (append 20 mt (append 19 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def g33p5r5 : List Pick := (append 33 ma (append 31 me (append 30 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def g33p5r6 : List Pick := (append 46 md (append 45 ma (append 42 mb [((Quad.plus mce (Quad.opposite mI)),[])])))

def g33p5rules : Rules := []

private def g33p5tree : Tree :=
  .split [.split [.leaf 24580,.split [.leaf 24580,.leaf 6917529306813981206,.split [.leaf 24580,.leaf 6201818260171570469879391305944066723190553880995865357,.split [.leaf 24580,.leaf 43535115127012668530671663836490217234733701040510100226364509413970454537230,.leaf 77371259444923314061993038,.leaf 274877932566,.leaf 1957252642809269634716948668376086,.leaf 4611686435039241294,.leaf 4611686443629175885,.leaf 16415],.leaf 4611686439334208269,.split [.leaf 24580,.split [.leaf 24580,.leaf 205688075962750177996262659041031862058049701359205779570189581,.leaf 412316885252,.leaf 274877932822,.leaf 1298074294120586788583127996458253,.leaf 4611686435039257869,.leaf 4611686447924143373,.leaf 16415],.leaf 411177520742892660001661514142416486718609211711000535976141897401895090707045790039864274155840525,.leaf 274877932566,.leaf 116056883438806037845533709,.leaf 4611686299747771402,.leaf 4611686443629175885,.leaf 16415],.leaf 4647715090324333334,.leaf 274877932301,.leaf 16415],.split [.leaf 24580,.leaf 1308215498317949551858186490766093,.leaf 412316877087,.leaf 4611686439334208269,.leaf 4611686298674029325,.leaf 4647715090324333334,.leaf 274877932301,.leaf 16415],.split [.leaf 24580,.leaf 368229926581281706588951697007399741514330432269,.leaf 412316885252,.leaf 4611686439334208269,.split [.leaf 24580,.leaf 412316885508,.leaf 32656233968843900617491895424782166646540767987705083531251254006305549982109013924548568077,.leaf 274877932566,.leaf 412316885252,.leaf 4611686299747771402,.leaf 4611686443629175885,.leaf 16415],.leaf 4647715090324333334,.leaf 274877932301,.leaf 16415],.leaf 4611686435039240772,.leaf 274877932045,.leaf 16415],.split [.leaf 24580,.leaf 6917529306813981197,.leaf 4611686435039240791,.leaf 77371259444923174475555347,.split [.leaf 24580,.leaf 368229926581281706588951697007399741514330432278,.leaf 412316885252,.leaf 4611686439334208278,.split [.leaf 24580,.leaf 412316885508,.leaf 136703178669883698509362085260547148952571598779704844725067126357721168331569010150969733506180118,.leaf 274877932566,.leaf 412316885252,.leaf 4611686299747771402,.leaf 1298074293818355225593075350922262,.leaf 16415],.leaf 4647715090324333334,.leaf 274877932301,.leaf 16415],.leaf 4611686435039240790,.leaf 274877932045,.leaf 16415],.split [.leaf 24580,.leaf 116661353122027040600564237,.leaf 6917529306813981206,.leaf 6917529306813981206,.split [.leaf 24580,.leaf 412316877325,.leaf 6917529311108948758,.split [.leaf 24580,.leaf 412316885508,.leaf 116056883510863631883461645,.leaf 274877932566,.leaf 116056883510863631883478038,.leaf 16394,.leaf 6953558112422880266,.leaf 16415],.leaf 77975722354730487989166858,.leaf 155346972432166283989066518,.leaf 274877932301,.leaf 16415],.leaf 274877932119,.leaf 274877932045,.leaf 16415]]]

private theorem g33p5check : Refuted g33p5rules [g33p5r4,g33p5r2,g33p5r1,g33p5r3,g33p5r5,g33p5r6] :=
  Grid.certified _ _ g33p5tree (by decide +kernel)

theorem g33p5 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g33p5rules)
    (h4 : D.c * (1-D.a) + (D.d * D.e + (-1)) = 0)
    (h2 : f 16 * D.d + (f 13 * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h1 : f 11 * D.c + (f 10 * D.d + (f 8 * (1-D.c) + (D.a * D.e + (-1)))) = 0)
    (h3 : f 23 * D.c + (f 20 * (1-D.c) + (f 19 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h5 : f 33 * D.a + (f 31 * D.e + (f 30 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h6 : f 46 * D.d + (f 45 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    : False := by
  apply g33p5check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ((D.rep_mcb.add (D.rep_mde.add D.rep_mI.neg)).init (f := f)).finish (by decide) h4
  · exact ((((D.rep_mat.add D.rep_mI.neg).init (f := f)).step D.rep_me (hf 13)).step D.rep_md (hf 16)).finish (by decide) h2
  · exact (((((D.rep_mae.add D.rep_mI.neg).init (f := f)).step D.rep_mt (hf 8)).step D.rep_md (hf 10)).step D.rep_mc (hf 11)).finish (by decide) h1
  · exact (((((D.rep_mdb.add D.rep_mI.neg).init (f := f)).step D.rep_me (hf 19)).step D.rep_mt (hf 20)).step D.rep_mc (hf 23)).finish (by decide) h3
  · exact (((((D.rep_mdt.add D.rep_mI.neg).init (f := f)).step D.rep_mb (hf 30)).step D.rep_me (hf 31)).step D.rep_ma (hf 33)).finish (by decide) h5
  · exact (((((D.rep_mce.add D.rep_mI.neg).init (f := f)).step D.rep_mb (hf 42)).step D.rep_ma (hf 45)).step D.rep_md (hf 46)).finish (by decide) h6

end Letac.Grid
