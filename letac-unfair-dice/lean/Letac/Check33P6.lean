module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P112

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g33p6r1 : List Pick := (append 11 mc (append 8 mt [((Quad.plus mae (Quad.opposite mI)),[])]))
def g33p6r2 : List Pick := (append 16 md (append 13 me [((Quad.plus mat (Quad.opposite mI)),[])]))
def g33p6r3 : List Pick := (append 23 mc (append 20 mt [((Quad.plus mdb (Quad.opposite mI)),[])]))
def g33p6r5 : List Pick := (append 33 ma (append 30 mb [((Quad.plus mce (Quad.plus mdt (Quad.opposite mI))),[])]))
def g33p6r6 : List Pick := (append 40 md (append 37 me [((Quad.plus mcb (Quad.opposite mI)),[])]))

def g33p6rules : Rules := []

private def g33p6tree : Tree :=
  .split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.leaf 6201818441432027443536940166812917389075660841112584985,.split [.leaf 24580,.leaf 6917529315403916292,.leaf 116056883366748440586380292,.leaf 368229937470316763527697996912174807809618101264],.leaf 16415],.leaf 412316885508,.leaf 16396],.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.leaf 101544249173154396775966525873724061420708240042302214689648444512810773300228,.leaf 1952182040408356663067623519446020,.leaf 6177873015918304748292109800764614999870134082947015696],.leaf 309335585803765928545830815073597981206373463207178755742196633,.leaf 16415],.leaf 412316885508,.leaf 16396],.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.leaf 6917529315403916301,.leaf 3250256332413318403437116960842756,.leaf 548063147431832508300712691157153291780938032142],.leaf 1947111439820832564955567647384351,.leaf 16415],.leaf 412316885508,.leaf 16396]],.split [.leaf 24580,.split [.leaf 24580,.leaf 412316885508,.split [.leaf 24580,.leaf 6177873379866487996244775098649234559122446348013568772,.leaf 32837251004019070176277638227667326100234,.leaf 16415],.leaf 16396],.split [.leaf 24580,.leaf 412316885508,.split [.leaf 24580,.split [.leaf 24580,.leaf 32667108542766797425648078805422630265601,.leaf 4611686439334208259,.leaf 4611686443629175829],.leaf 32837251009089670763804186297915119018762,.leaf 16415],.leaf 16396],.split [.leaf 24580,.leaf 412316885508,.split [.leaf 24580,.split [.leaf 24580,.leaf 43648192483180330301380428862069441420759390402717121356305416852367797699594,.leaf 116056883474834693130576897,.leaf 1096126261005568772730811356508200676228256015379],.split [.leaf 24580,.leaf 29287258684683213346184961029770245628398513994054095010650990811860005045267,.leaf 6917529444252926739,.leaf 4611686439334208342],.leaf 16415],.leaf 16396]],.leaf 16406]

private theorem g33p6check : Refuted g33p6rules [g33p6r1,g33p6r2,g33p6r3,g33p6r5,g33p6r6] :=
  Grid.certified _ _ g33p6tree (by decide +kernel)

theorem g33p6 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g33p6rules)
    (h1 : f 11 * D.c + (f 8 * (1-D.c) + (D.a * D.e + (-1))) = 0)
    (h2 : f 16 * D.d + (f 13 * D.e + (D.a * (1-D.c) + (-1))) = 0)
    (h3 : f 23 * D.c + (f 20 * (1-D.c) + (D.d * (1-D.a) + (-1))) = 0)
    (h5 : f 33 * D.a + (f 30 * (1-D.a) + (D.c * D.e + (D.d * (1-D.c) + (-1)))) = 0)
    (h6 : f 40 * D.d + (f 37 * D.e + (D.c * (1-D.a) + (-1))) = 0)
    : False := by
  apply g33p6check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact ((((D.rep_mae.add D.rep_mI.neg).init (f := f)).step D.rep_mt (hf 8)).step D.rep_mc (hf 11)).finish (by decide) h1
  · exact ((((D.rep_mat.add D.rep_mI.neg).init (f := f)).step D.rep_me (hf 13)).step D.rep_md (hf 16)).finish (by decide) h2
  · exact ((((D.rep_mdb.add D.rep_mI.neg).init (f := f)).step D.rep_mt (hf 20)).step D.rep_mc (hf 23)).finish (by decide) h3
  · exact ((((D.rep_mce.add (D.rep_mdt.add D.rep_mI.neg)).init (f := f)).step D.rep_mb (hf 30)).step D.rep_ma (hf 33)).finish (by decide) h5
  · exact ((((D.rep_mcb.add D.rep_mI.neg).init (f := f)).step D.rep_me (hf 37)).step D.rep_md (hf 40)).finish (by decide) h6

end Letac.Grid
