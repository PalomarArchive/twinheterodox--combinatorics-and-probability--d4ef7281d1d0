module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis25P39

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g24p2r2 : List Pick := (append 13 md [((Quad.plus mcb (Quad.plus mae (Quad.opposite mI))),[])])
def g24p2r3 : List Pick := (append 20 me (append 19 md [((Quad.plus mat (Quad.opposite mI)),[])]))
def g24p2r4 : List Pick := (append 34 ma (append 30 mb [((Quad.plus mcd (Quad.opposite mI)),[])]))
def g24p2r1 : List Pick := (append 11 mc (append 9 mt (append 8 me [((Quad.plus mad (Quad.opposite mI)),[])])))
def g24p2r5 : List Pick := (append 40 ma (append 37 md (append 36 mb [((Quad.plus mce (Quad.opposite mI)),[])])))
def g24p2r6 : List Pick := (append 46 maH (append 43 mdH (append 42 mbH [((Quad.plus mctH (Quad.opposite mIH)),[])])))
def g24p2r0 : List Pick := (append 5 mcL (append 3 mtL (append 2 meL (append 1 mdL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))

def g24p2rules : Rules := []

private def g24p2tree : Tree :=
  .split [.leaf 24580,.split [.leaf 24580,.split [.leaf 24580,.leaf 6917529444252926486,.split [.leaf 24580,.split [.leaf 24580,.leaf 116056885672591447652582404,.leaf 116056885672591315582338052,.leaf 58009127144395537729455926680154714516866440330184421610713061967322348061699,.leaf 4320331659098969054836646041250434915269951666656196270080961779090584,.leaf 16406,.leaf 274877932310,.leaf 16415],.split [.leaf 24580,.leaf 412316885252,.leaf 369657250412166626134128260202341632752369058835,.split [.leaf 24577,.leaf 412316885761,.leaf 116056883366748308516136341,.leaf 21778073455404475405892259958659192210819,.split [.leaf 24579,.leaf 412316877333,.leaf 116056885888764238356301315,.leaf 21778073475686885009541678582797053224469,.leaf 412316886019,.leaf 274877932804,.leaf 102844041154120048896586565400494114645766465195720998716990998,.leaf 274877932319,.leaf 4543259868483788045070732296774933,.leaf 77371259534995310904362636,.leaf 102844041082284309000527032270621815963362758334094800022709781,.leaf 4611686447924143702,.leaf 16388,.leaf 16397,.leaf 16406,.leaf 16415],.leaf 16388,.leaf 274877932548,.leaf 16397],.leaf 103245778538613744337833136288379318704611662694173779366528131,.leaf 16406,.leaf 274877932310,.leaf 16415],.split [.leaf 24580,.leaf 1952182040408356645053361375167520,.leaf 116359117055437364879442963,.leaf 206491550947245133960918825555787853509702793159343971116295190,.leaf 6917529306813981462,.leaf 16406,.leaf 274877932310,.leaf 16415],.leaf 32667108542766797425648096819959652434772,.leaf 21778073450333912597297484773442048779094,.leaf 4611686435039240708,.leaf 16415],.leaf 16397],.split [.leaf 24580,.split [.leaf 24580,.leaf 116056885762663298466071364,.leaf 412316885252,.leaf 77371259444923584644924173,.leaf 116056885672591443357614980,.leaf 4611686435039240708,.leaf 1308215496806792205282305984455493,.leaf 16415],.split [.leaf 24580,.leaf 32667108547837436396567039753935535489804,.split [.leaf 24580,.leaf 412316885252,.leaf 54445181993100707000628690684596256261124,.leaf 549490383895220963192524868172753835475198821388,.leaf 365375431621222750548613627629869396709932549251,.leaf 16406,.leaf 274877932063,.leaf 16415],.leaf 4611686435039240707,.leaf 6917529448547894028,.leaf 21948213964474863397368971325362399109913,.leaf 274877931779,.leaf 16415],.leaf 16397],.split [.leaf 24580,.split [.leaf 24580,.leaf 1957252720180524341853157310104095,.leaf 116056885672591308066144854,.leaf 116056883456820289252385538,.leaf 6201818440004780261254535737878668786086347382135472919,.split [.leaf 24580,.leaf 548063136287585620394674517005238539923549611141,.leaf 412316877587,.leaf 274877932063,.leaf 425541902447494611620348700,.leaf 16406,.leaf 6153927954352732293607813029691258748887152682929767447,.leaf 16415],.leaf 16397,.leaf 16415],.split [.leaf 24580,.leaf 412316877325,.leaf 54445180040918702860046543998807990887190,.leaf 15372846269677123799466855519994770564984240107016971036,.split [.leaf 24580,.leaf 6917529448547894044,.leaf 412316877587,.leaf 9242864826973674960614680144686923857440002770592637982,.leaf 6153927954352721064289030248639817508346589035532149788,.leaf 16406,.leaf 274877932063,.leaf 16415],.leaf 21778073450333912597297484773442048779094,.leaf 5192297130543144157510030229267295,.leaf 16415],.leaf 16397]]]

private theorem g24p2check : Refuted g24p2rules [g24p2r2,g24p2r3,g24p2r4,g24p2r1,g24p2r5,g24p2r6,g24p2r0] :=
  Grid.certified _ _ g24p2tree (by decide +kernel)

theorem g24p2 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g24p2rules)
    (h2 : f 13 * D.d + (D.c * (1-D.a) + (D.a * D.e + (-1))) = 0)
    (h3 : f 20 * D.e + (f 19 * D.d + (D.a * (1-D.c) + (-1))) = 0)
    (h4 : f 34 * D.a + (f 30 * (1-D.a) + (D.c * D.d + (-1))) = 0)
    (h1 : f 11 * D.c + (f 9 * (1-D.c) + (f 8 * D.e + (D.a * D.d + (-1)))) = 0)
    (h5 : f 40 * D.a + (f 37 * D.d + (f 36 * (1-D.a) + (D.c * D.e + (-1)))) = 0)
    (h6 : f 46 * D.a + (f 43 * D.d + (f 42 * (1-D.a) + (D.c * (1-D.c) + (-1)))) = 0)
    (h0 : f 5 * D.c + (f 3 * (1-D.c) + (f 2 * D.e + (f 1 * D.d + (D.a * (1-D.a) + (-1))))) = 0)
    : False := by
  apply g24p2check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (((D.rep_mcb.add (D.rep_mae.add D.rep_mI.neg)).init (f := f)).step D.rep_md (hf 13)).finish (by decide) h2
  · exact ((((D.rep_mat.add D.rep_mI.neg).init (f := f)).step D.rep_md (hf 19)).step D.rep_me (hf 20)).finish (by decide) h3
  · exact ((((D.rep_mcd.add D.rep_mI.neg).init (f := f)).step D.rep_mb (hf 30)).step D.rep_ma (hf 34)).finish (by decide) h4
  · exact (((((D.rep_mad.add D.rep_mI.neg).init (f := f)).step D.rep_me (hf 8)).step D.rep_mt (hf 9)).step D.rep_mc (hf 11)).finish (by decide) h1
  · exact (((((D.rep_mce.add D.rep_mI.neg).init (f := f)).step D.rep_mb (hf 36)).step D.rep_md (hf 37)).step D.rep_ma (hf 40)).finish (by decide) h5
  · exact (((((D.rep_mctH.add D.rep_mIH.neg).init (f := f)).step D.rep_mbH (hf 42)).step D.rep_mdH (hf 43)).step D.rep_maH (hf 46)).finish (by decide) h6
  · exact ((((((D.rep_mabL.add D.rep_mIL.neg).init (f := f)).step D.rep_mdL (hf 1)).step D.rep_meL (hf 2)).step D.rep_mtL (hf 3)).step D.rep_mcL (hf 5)).finish (by decide) h0

end Letac.Grid
