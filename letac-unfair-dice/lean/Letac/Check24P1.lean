module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P138

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g24p1r1 : List Pick := (append 8 me [((Quad.plus mcb (Quad.plus mad (Quad.opposite mI))),[])])
def g24p1r3 : List Pick := (append 20 me (append 19 md [((Quad.plus mat (Quad.opposite mI)),[])]))
def g24p1r5 : List Pick := (append 40 ma (append 36 mb [((Quad.plus mce (Quad.opposite mI)),[])]))
def g24p1r2 : List Pick := (append 17 mc (append 15 mt (append 13 md [((Quad.plus mae (Quad.opposite mI)),[])])))
def g24p1r4 : List Pick := (append 34 ma (append 32 me (append 30 mb [((Quad.plus mcd (Quad.opposite mI)),[])])))
def g24p1r6 : List Pick := (append 46 maH (append 44 meH (append 42 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])])))
def g24p1r0 : List Pick := (append 5 mcL (append 3 mtL (append 2 meL (append 1 mdL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))

def g24p1rules : Rules := []

private def g24p1tree : Tree :=
  .split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.leaf 116056885762663298466071364,.leaf 412316885252,.leaf 274877932054,.leaf 6917529448547894037,.leaf 77371259444923586792415751,.leaf 65334216421284638019293167041387532673878,.leaf 16415],.split [.leaf 24580,.leaf 32667108547837436396567039753935535489813,.split [.leaf 24580,.leaf 412316885252,.leaf 1947111440425297834649097714287684,.leaf 549490383895220963192524868172753835475198821397,.leaf 365375431621222750548613627629869396709932549251,.leaf 16397,.leaf 274877932063,.leaf 16415],.leaf 274877932054,.leaf 6917529448547894037,.leaf 21948213964474863397368971325362399109968,.leaf 274877931779,.leaf 16415],.leaf 16406],.split [.leaf 24580,.leaf 6917529444252926477,.split [.leaf 24580,.split [.leaf 24580,.leaf 116056885672591447652582404,.leaf 116056885672591315582338052,.leaf 487564404068532548864214869481958994835988063946332560943316602903950593301369865219,.leaf 730398001122737528064571757874006818954693155060674323608125295351478690240635356181,.leaf 16397,.leaf 274877932301,.leaf 16415],.split [.leaf 24580,.leaf 412316885252,.leaf 76223251533999970532458947516521194226698,.split [.leaf 24577,.leaf 412316885511,.leaf 116056883366748308516136332,.leaf 21778073455404475708123714862317559629205,.split [.leaf 24579,.leaf 116056885888764238356301315,.leaf 412316877324,.leaf 21778073475686885009541678582797053224460,.leaf 412316886019,.leaf 1725436692755561422104318666799409715849648587958930223263951913772574,.leaf 4611686307263980804,.leaf 274877932319,.leaf 6917529311108949260,.leaf 102844044290946673564263319331295273743028049952403910186542604,.leaf 21778073475686886520701168872100187883139,.leaf 4611686447924143693,.leaf 4611686307263964420,.leaf 16397,.leaf 16406,.leaf 16415],.leaf 16388,.leaf 274877932548,.leaf 16406],.leaf 103245778538613744337833136288379318704611662694173779366528131,.leaf 16397,.leaf 274877932301,.leaf 16415],.split [.leaf 24580,.leaf 5846404761680734433474068986496032,.leaf 116359117055437364879442954,.leaf 206491550947245133960918825555787853509702793159343971116295181,.leaf 6917529306813981453,.leaf 16397,.leaf 274877932301,.leaf 16415],.leaf 32667108542766797425648096819959652434763,.leaf 21778073450333912597297484773442048779085,.leaf 4611686435039240708,.leaf 16415],.leaf 16406],.split [.leaf 24580,.split [.leaf 24580,.leaf 1957252720180524341853157310104095,.leaf 116056885672591308066144845,.leaf 116056883456820289252385538,.leaf 6201818440004780261254535737878668786086347382135472910,.split [.leaf 24580,.leaf 15324956147973226838015875355229034273365052299835106373,.leaf 412316877578,.leaf 274877932063,.leaf 6917529448547894044,.leaf 16397,.leaf 6153927954352732293607813029691258748887152682929767438,.leaf 16415],.leaf 16406,.leaf 16415],.split [.leaf 24580,.leaf 412316877334,.leaf 54445180040918702860046543998807990887181,.leaf 43648197652750055117627558581346598324730261773452031077742397117292188082972,.split [.leaf 24580,.leaf 6917529448547894044,.leaf 412316877578,.leaf 43761270702066031122985522487646402305497097098059058159413899910419639804940,.leaf 21863144021781697412730443643540163552266,.leaf 16397,.leaf 274877932063,.leaf 16415],.leaf 21778073450333912597297484773442048779085,.leaf 5192297130543144157510030229267295,.leaf 16415],.leaf 16406]]]

private theorem g24p1check : Refuted g24p1rules [g24p1r1,g24p1r3,g24p1r5,g24p1r2,g24p1r4,g24p1r6,g24p1r0] :=
  Grid.certified _ _ g24p1tree (by decide +kernel)

theorem g24p1 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g24p1rules)
    (h1 : f 8 * D.e + (D.c * (1-D.a) + (D.a * D.d + (-1))) = 0)
    (h3 : f 20 * D.e + (f 19 * D.d + (D.a * (1-D.c) + (-1))) = 0)
    (h5 : f 40 * D.a + (f 36 * (1-D.a) + (D.c * D.e + (-1))) = 0)
    (h2 : f 17 * D.c + (f 15 * (1-D.c) + (f 13 * D.d + (D.a * D.e + (-1)))) = 0)
    (h4 : f 34 * D.a + (f 32 * D.e + (f 30 * (1-D.a) + (D.c * D.d + (-1)))) = 0)
    (h6 : f 46 * D.a + (f 44 * D.e + (f 42 * (1-D.a) + (D.c * (1-D.c) + (-1)))) = 0)
    (h0 : f 5 * D.c + (f 3 * (1-D.c) + (f 2 * D.e + (f 1 * D.d + (D.a * (1-D.a) + (-1))))) = 0)
    : False := by
  apply g24p1check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (((D.rep_mcb.add (D.rep_mad.add D.rep_mI.neg)).init (f := f)).step D.rep_me (hf 8)).finish (by decide) h1
  · exact ((((D.rep_mat.add D.rep_mI.neg).init (f := f)).step D.rep_md (hf 19)).step D.rep_me (hf 20)).finish (by decide) h3
  · exact ((((D.rep_mce.add D.rep_mI.neg).init (f := f)).step D.rep_mb (hf 36)).step D.rep_ma (hf 40)).finish (by decide) h5
  · exact (((((D.rep_mae.add D.rep_mI.neg).init (f := f)).step D.rep_md (hf 13)).step D.rep_mt (hf 15)).step D.rep_mc (hf 17)).finish (by decide) h2
  · exact (((((D.rep_mcd.add D.rep_mI.neg).init (f := f)).step D.rep_mb (hf 30)).step D.rep_me (hf 32)).step D.rep_ma (hf 34)).finish (by decide) h4
  · exact (((((D.rep_mctH.add D.rep_mIH.neg).init (f := f)).step D.rep_mbH (hf 42)).step D.rep_meH (hf 44)).step D.rep_maH (hf 46)).finish (by decide) h6
  · exact ((((((D.rep_mabL.add D.rep_mIL.neg).init (f := f)).step D.rep_mdL (hf 1)).step D.rep_meL (hf 2)).step D.rep_mtL (hf 3)).step D.rep_mcL (hf 5)).finish (by decide) h0

end Letac.Grid
