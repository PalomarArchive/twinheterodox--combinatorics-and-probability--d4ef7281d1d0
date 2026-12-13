module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Place33P13

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g33p10r2 : List Pick := [((Quad.plus mde (Quad.plus mat (Quad.opposite mI))),[])]
def g33p10r1 : List Pick := (append 10 md [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])])
def g33p10r3 : List Pick := (append 23 mc (append 20 mt (append 19 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def g33p10r4 : List Pick := (append 33 ma (append 31 me (append 30 mb [((Quad.plus mdt (Quad.opposite mI)),[])])))
def g33p10r5 : List Pick := (append 46 md (append 45 ma (append 42 mb [((Quad.plus mce (Quad.opposite mI)),[])])))
def g33p10r6 : List Pick := (append 52 mdH (append 51 maH (append 48 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])])))

def g33p10rules : Rules := []

private def g33p10tree : Tree :=
  .split [.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.leaf 116056883510863632957219853,.leaf 116056885744648904251565069,.leaf 274877932697,.leaf 6917529315403916292,.leaf 274877931807,.leaf 274877932557,.leaf 16415],.leaf 43556144938344651915500936094606218552077,.leaf 4611686435039240964,.split [.leaf 24580,.leaf 116056883510863632957219853,.leaf 116056885744648904251565069,.leaf 274877932697,.leaf 6917529315403916292,.leaf 4647715094619251725,.leaf 274877932557,.leaf 16415],.leaf 2596148546835456761374840551695117,.leaf 77371259444923172328104717,.leaf 16415],.split [.leaf 24580,.leaf 1947111400530743391451466331874061,.split [.leaf 24580,.leaf 116056883510863632957219853,.leaf 412316885508,.leaf 274877932697,.leaf 6917529315403916292,.split [.leaf 24577,.leaf 116359121667123383306872077,.leaf 412316885767,.leaf 16388,.leaf 116056883366748438438897049,.leaf 77371259444923183065490829,.leaf 274877932813,.leaf 16397],.leaf 274877932557,.leaf 16415],.leaf 1298074331899518489410831969723157,.leaf 1298074293818352883721265897038605,.leaf 4611686435039240964,.leaf 4611686435039257366,.leaf 16415],.leaf 274877932054,.leaf 116056883366748436291428877,.split [.leaf 24580,.split [.leaf 24580,.leaf 3245185653850076526252503177667588,.leaf 116056885672591310213637133,.leaf 16406,.leaf 6917529315403916292,.leaf 274877931807,.leaf 274877932557,.leaf 16415],.split [.leaf 24580,.leaf 1952182272522118694806056704500749,.split [.leaf 24577,.leaf 116359121667123391896806678,.leaf 77371259444923183065490829,.leaf 43556146231348228484983301032613148386573,.leaf 6917529319698883862,.leaf 154266067669600007323411579211833248858698738821507145021809936,.leaf 274877932813,.leaf 16397],.leaf 274877932697,.leaf 6917529315403916292,.split [.leaf 24577,.leaf 116359121667123391896806678,.leaf 154667802084883780733705153536577488153603083085304344214545676,.leaf 16388,.leaf 6917529319698883862,.leaf 77371259444923183065490829,.leaf 274877932813,.leaf 16397],.leaf 274877932557,.leaf 16415],.split [.leaf 24580,.leaf 54530253842340373310672598988479862580237,.leaf 10338662072184772668130991112276473234698144699510432938633736665577864341837976842139274274992590826972182,.leaf 77371257139080301627073558,.leaf 54445180035848061773507416738815514027030,.leaf 1280241202645743663061671136084604888436581655573,.leaf 274877932557,.leaf 16415],.leaf 369657185163022723408716992792414769767419765529,.leaf 274877932301,.leaf 4629700691814851350,.leaf 16415],.leaf 4611686302968996364,.leaf 16415]]]

private theorem g33p10check : Refuted g33p10rules [g33p10r2,g33p10r1,g33p10r3,g33p10r4,g33p10r5,g33p10r6] :=
  Grid.certified _ _ g33p10tree (by decide +kernel)

theorem g33p10 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g33p10rules)
    (h2 : D.d * D.e + (D.a * (1-D.c) + (-1)) = 0)
    (h1 : f 10 * D.d + (D.c * (1-D.a) + (D.a * D.e + (-1))) = 0)
    (h3 : f 23 * D.c + (f 20 * (1-D.c) + (f 19 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h4 : f 33 * D.a + (f 31 * D.e + (f 30 * (1-D.a) + (D.d * (1-D.c) + (-1)))) = 0)
    (h5 : f 46 * D.d + (f 45 * D.a + (f 42 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h6 : f 52 * D.d + (f 51 * D.a + (f 48 * (1-D.a) + (D.c * (1-D.c) + (-1)))) = 0)
    : False := by
  apply g33p10check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ((D.rep_mde.add (D.rep_mat.add D.rep_mI.neg)).init (f := f)).finish (by decide) h2
  · exact (((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := f)).step D.rep_md (hf 10)).finish (by decide) h1
  · exact (((((D.rep_mdb.add D.rep_mI.neg).init (f := f)).step D.rep_me (hf 19)).step D.rep_mt (hf 20)).step D.rep_mc (hf 23)).finish (by decide) h3
  · exact (((((D.rep_mdt.add D.rep_mI.neg).init (f := f)).step D.rep_mb (hf 30)).step D.rep_me (hf 31)).step D.rep_ma (hf 33)).finish (by decide) h4
  · exact (((((D.rep_mce.add D.rep_mI.neg).init (f := f)).step D.rep_mb (hf 42)).step D.rep_ma (hf 45)).step D.rep_md (hf 46)).finish (by decide) h5
  · exact (((((D.rep_mctH.add D.rep_mIH.neg).init (f := f)).step D.rep_mbH (hf 48)).step D.rep_maH (hf 51)).step D.rep_mdH (hf 52)).finish (by decide) h6

end Letac.Grid
