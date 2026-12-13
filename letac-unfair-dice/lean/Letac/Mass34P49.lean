module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P135

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w34p49r2 : List Pick := (choose 20 mc (choose 17 mt [((Quad.plus mde (Quad.plus mag (Quad.opposite mI))),[])]))
def w34p49r3 : List Pick := (choose 26 md (choose 23 mg [((Quad.plus mce (Quad.plus mat (Quad.opposite mI))),[])]))
def w34p49r4 : List Pick := (choose 34 mc (choose 31 mt (choose 29 me [((Quad.plus mdb (Quad.opposite mI)),[])])))
def w34p49r6 : List Pick := (choose 53 ma (choose 50 me (choose 49 mb [((Quad.plus mcg (Quad.plus mdt (Quad.opposite mI))),[])])))
def w34p49r7 : List Pick := (choose 61 md (choose 58 mg (choose 57 me [((Quad.plus mcb (Quad.opposite mI)),[])])))
def w34p49r0 : List Pick := (choose 6 mcL (choose 5 mdL (choose 3 mtL (choose 2 mgL [((Quad.plus mabL (Quad.opposite mIL)),[])]))))
def w34p49r1 : List Pick := (choose 13 mc (choose 12 md (choose 10 mt (choose 9 mg [((Quad.plus mae (Quad.opposite mI)),[])]))))

def w34p49rules : Rules := [[10, 98], [12, 98], [98, 122], [46, 106], [46, 68], [52, 58], [52, 62], [68, 98], [52, 100], [24, 58], [26, 114], [34, 122], [34, 106], [10, 100], [12, 100], [26, 100], [34, 52], [40, 46], [40, 100], [40, 114], [40, 116], [4, 106], [6, 106]]

private def w34p49tree : Tree :=
  .split [.split [.leaf 98313,.split [.leaf 98313,.leaf 467854310709664279345334317,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98311,.leaf 7788445756865478548535452561937435,.leaf 36779894470828055815186245486840354222409095772484244577,.leaf 1461501769700748923875722804047554654942626157613,.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 27670117261615665197,.leaf 1099511730293,.leaf 4,.leaf 4,.leaf 4,.leaf 4],.leaf 174224579733095739875457144579865530633333,.leaf 309485028844551604134841461,.leaf 6,.leaf 6,.leaf 6,.leaf 6],.leaf 7849292826098225082445815563323509,.leaf 8,.leaf 8,.leaf 8,.leaf 8],.split [.leaf 98313,.leaf 10,.leaf 12,.leaf 10,.split [.leaf 98313,.leaf 14,.leaf 16,.leaf 16,.leaf 5253144396830820419496126907190299,.leaf 14,.leaf 16,.leaf 16],.leaf 10,.leaf 12,.leaf 10],.leaf 1099511792667],.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98313,.split [.leaf 98311,.leaf 27670117777011707915,.leaf 130668434191349756466600751720775238620169,.split [.leaf 98313,.leaf 618671208339534375056944565626490876390111818909046170366055433,.leaf 114074018605600425045379428485228237993129432584032189555956947748558228022119312889183606865,.leaf 24519930868942731668783226714733952416305248503536391959,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 20,.leaf 20,.leaf 20,.leaf 20,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 3908103609672864906977857344517571174846481288843109825110614934121972316581742645269,.leaf 311902879907320084411026513,.leaf 22,.leaf 22,.leaf 22,.leaf 22],.leaf 87112291266034289145605990439250724751895,.leaf 1099511727185,.leaf 24,.leaf 24,.leaf 24,.leaf 24],.split [.leaf 98313,.split [.leaf 98313,.leaf 6955666857189099157093058176992887687682750666942306147749884407648343,.leaf 2203670568546721109360904093212033529149558723117,.split [.leaf 98311,.leaf 10406540853336659519852268164252488541848694793688140876296226697450559,.leaf 7788445605749761040655337008469055,.leaf 5192297175273420902372305698656265,.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 22,.leaf 22,.leaf 22,.leaf 22],.split [.leaf 98313,.leaf 49231422904070861375442604752531281498011062364977335837,.split [.leaf 98311,.leaf 60682872293165114237884047102275228926117299002296337411923073784506206172930604090705603309857488613070521225043360486451,.leaf 27670117777011707951,.leaf 146921227563800554277049363848553882481195916639157922143526967503430046398402289931701687341,.leaf 26,.leaf 26,.leaf 26,.leaf 26,.leaf 28,.leaf 28,.leaf 28,.leaf 28,.leaf 26,.leaf 26,.leaf 26,.leaf 26],.split [.leaf 98311,.leaf 289480230156796934763249543375722343084697087198376959903188591859324288046141,.leaf 7788445605749761040655337008469055,.leaf 5192297175273420902372305698656265,.leaf 26,.leaf 26,.leaf 26,.leaf 26,.leaf 28,.leaf 28,.leaf 28,.leaf 28,.leaf 26,.leaf 26,.leaf 26,.leaf 26],.leaf 22,.leaf 22,.leaf 22,.leaf 22],.leaf 24807273765728109774147760667251669556302643364450339903,.leaf 24,.leaf 24,.leaf 24,.leaf 24],.split [.leaf 98313,.split [.leaf 98313,.leaf 464227533755223593036386837,.leaf 174592790611000426158579803692978106141276393929039864080050806969180769914925,.split [.leaf 98311,.leaf 464227533539051369268318253,.leaf 130668434231914423349251325528551993709631,.leaf 309485028700436394584150019,.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 22,.leaf 22,.leaf 22,.leaf 22],.split [.leaf 98313,.leaf 464227533755223593036386837,.split [.leaf 98311,.leaf 8742010191417805704904314767112084878867150627928219770807950652486333391269716399411,.leaf 61491391615502927791166273475822317276322283450332680225,.leaf 49143498757076329458135827834316533925390598820065357097990119948522432340188144988791804973,.leaf 26,.leaf 26,.leaf 26,.leaf 26,.leaf 28,.leaf 28,.leaf 28,.leaf 28,.leaf 26,.leaf 26,.leaf 26,.leaf 26],.split [.leaf 98311,.leaf 85819753234329147203869725729112707136608075280300479807,.leaf 392005297199209760918192448853159415254085,.split [.leaf 98313,.leaf 1649267509291,.leaf 1649267511357,.leaf 309485028988666787915731971,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 30,.leaf 30,.leaf 30,.leaf 30,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 26,.leaf 26,.leaf 26,.leaf 26,.leaf 28,.leaf 28,.leaf 28,.leaf 28,.leaf 26,.leaf 26,.leaf 26,.leaf 26],.leaf 22,.leaf 22,.leaf 22,.leaf 22],.split [.leaf 98313,.leaf 774921496489841900487021191,.leaf 3085321082331848929492659948192408091716367514123669567457890879,.split [.leaf 98311,.leaf 131349001419927857482316973634521822990381,.leaf 464227533971396933495886911,.split [.leaf 98313,.leaf 466645394041364123052217407,.leaf 1649267511357,.leaf 411376176684881803482474147439975800219801654866547517757232183,.leaf 18,.leaf 18,.leaf 18,.leaf 18,.leaf 30,.leaf 30,.leaf 30,.leaf 30,.leaf 18,.leaf 18,.leaf 18,.leaf 18],.leaf 0,.leaf 0,.leaf 0,.leaf 0,.leaf 2,.leaf 2,.leaf 2,.leaf 2,.leaf 0,.leaf 0,.leaf 0,.leaf 0],.leaf 22,.leaf 22,.leaf 22,.leaf 22],.leaf 24,.leaf 24,.leaf 24,.leaf 24],.leaf 8,.leaf 8,.leaf 8,.leaf 8],.leaf 32,.leaf 32],.split [.leaf 98313,.leaf 34,.split [.leaf 98313,.leaf 10,.leaf 12,.leaf 10,.split [.leaf 98313,.leaf 14,.leaf 36,.leaf 36,.split [.leaf 98313,.leaf 38,.leaf 40,.leaf 38,.split [.leaf 98311,.leaf 42,.leaf 44,.leaf 42,.leaf 464227533466993208294738951,.leaf 42,.leaf 44,.leaf 42,.leaf 130668434191349745586268591361332139330817,.leaf 42,.leaf 44,.leaf 42,.leaf 1099511729179,.leaf 42,.leaf 44,.leaf 42],.leaf 38,.leaf 40,.leaf 38],.leaf 14,.leaf 36,.leaf 36],.leaf 10,.leaf 12,.leaf 10],.leaf 34],.leaf 65671]

private theorem w34p49check : Rejected w34p49rules [w34p49r2,w34p49r3,w34p49r4,w34p49r6,w34p49r7,w34p49r0,w34p49r1] :=
  certify _ _ w34p49tree (by decide +kernel)

theorem w34p49 (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w34p49rules)
    (h2 : f 20 * D.c + (f 17 * (1-D.c) + (D.d * D.e + (D.a * D.g + (-1)))) = 0)
    (h3 : f 26 * D.d + (f 23 * D.g + (D.c * D.e + (D.a * (1-D.c) + (-1)))) = 0)
    (h4 : f 34 * D.c + (f 31 * (1-D.c) + (f 29 * D.e + (D.d * (1-D.a) + (-1)))) = 0)
    (h6 : f 53 * D.a + (f 50 * D.e + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1))))) = 0)
    (h7 : f 61 * D.d + (f 58 * D.g + (f 57 * D.e + (D.c * (1-D.a) + (-1)))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (D.a * (1-D.a) + (-1))))) = 0)
    (h1 : f 13 * D.c + (f 12 * D.d + (f 10 * (1-D.c) + (f 9 * D.g + (D.a * D.e + (-1))))) = 0)
    : False := by
  apply w34p49check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish (addChoice (addChoice ((D.rep_mde.add (D.rep_mag.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 17)) D.rep_mc (hf 20)) (by decide) h2
  · exact finish (addChoice (addChoice ((D.rep_mce.add (D.rep_mat.add D.rep_mI.neg)).init (f := literal f)) D.rep_mg (hf 23)) D.rep_md (hf 26)) (by decide) h3
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mdb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 29)) D.rep_mt (hf 31)) D.rep_mc (hf 34)) (by decide) h4
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_me (hf 50)) D.rep_ma (hf 53)) (by decide) h6
  · exact finish (addChoice (addChoice (addChoice ((D.rep_mcb.add D.rep_mI.neg).init (f := literal f)) D.rep_me (hf 57)) D.rep_mg (hf 58)) D.rep_md (hf 61)) (by decide) h7
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
  · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mae.add D.rep_mI.neg).init (f := literal f)) D.rep_mg (hf 9)) D.rep_mt (hf 10)) D.rep_md (hf 12)) D.rep_mc (hf 13)) (by decide) h1

end Letac.Wide
