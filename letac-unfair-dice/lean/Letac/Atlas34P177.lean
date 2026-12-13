module

public import Letac.ShiftProof
public import Letac.Mass34P177

@[expose] public section
noncomputable section
namespace Letac.Wide
open Grid Packed

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

def w34p177s0 : Shift :=
  ⟨[4], [],
    (free mc (free md (free ma (free mt (free mg [((Quad.plus me (Quad.opposite mI)),[])])))))⟩

def w34p177s1 : Shift :=
  ⟨[154, 98], [],
    (free mc (free md (free ma (free mb [((Quad.plus mg (Quad.plus me (Quad.opposite mI))),[])]))))⟩

def w34p177s2 : Shift :=
  ⟨[4, 6], [],
    (free mc (free md (free ma (free mt [((Quad.plus mg (Quad.plus me (Quad.opposite mI))),[])]))))⟩

def w34p177direct : Rules := [[5, 20],
    [98, 157],
    [20, 162],
    [107, 164],
    [6, 162],
    [10, 27],
    [12, 98],
    [20, 106],
    [26, 98],
    [11, 26],
    [4, 21],
    [106, 165],
    [99, 156],
    [26, 154],
    [6, 106],
    [12, 154]]

def w34p177atlas : Atlas :=
  ⟨[w34p177r5,w34p177r0,w34p177r4,w34p177r1,w34p177r3,w34p177r2],w34p177direct,[],[w34p177s0,w34p177s1,w34p177s2]⟩

private def w34p177steps : List Step :=
  [.direct 0,
    .direct 1,
    .shift 0 [49156, 9223372870078481408, 549755863553, 549755863589, 58122214846442737036616959195880536269506485250257575095571816699578347014669, 464832023758686484928023098, 549755863553, 549755864086, 270251505881779242640367550640428061234018189934891455859639550383962624625858702921083019496890768562939112770832, 309485023800519179666246705, 304893004695948718063596936565546765404703, 773712547900025111490644547, 5202438682306687085607817857518623, 464832023758686484928023107, 549755863565, 549755864095, 4382388469904775040668157313011938719862298542121542091340236373887948501476796582925, 549755863592, 32790, 32826, 464227537934563467415603743, 549755864086, 32790, 32826, 549755863565, 549755863601, 32799, 32835, 549755863565, 549755864095, 32799, 32835],
    .shift 1 [3464353969481154455729476729805763648531036513048971166343060512689174, 549755864085, 549755864086, 32826, 2616430993613584878938998985247802, 2626572353157915444679521878461635, 7798586956831596493603140169452611, 32835, 549755866170, 549755864086, 549755864086, 32826, 7808728316375926879199128212065347, 9295430180648567875, 549755864095, 32835],
    .direct 2,
    .direct 3,
    .shift 2 [43896427928949725585807871638051680733733, 549755863589, 464832023758686484928023098, 549755863592, 309485023800519179666246705, 618970033946123975612516931, 464832023758686484928023107, 549755863601, 549755863592, 32826, 549755863592, 32826, 549755863601, 32835, 549755863601, 32835],
    .direct 4,
    .direct 5,
    .direct 6,
    .direct 7,
    .direct 8,
    .direct 9,
    .direct 10,
    .direct 11,
    .direct 12,
    .direct 13,
    .direct 14,
    .direct 15]

theorem w34p177ban (D : Vars) (f : ℕ → ℝ) (h : Valid D.base f w34p177atlas) :
    Ban (literal f) w34p177rules :=
  sweep_ok (st := w34p177steps) D.pos h (by decide +kernel)

theorem w34p177end (D : Vars) (f : ℕ → ℝ) (hf : ∀ i, f i = 0 ∨ f i = 1)
    (hd : Ban (literal f) w34p177direct)
    (hp : ∀ p ∈ [], Template f p)
    (hs : ∀ s ∈ [w34p177s0,w34p177s1,w34p177s2], Applies D.base f s)
    (h5 : f 82 * D.d + (f 81 * D.a + (f 78 * D.e + (f 77 * (1-D.a) + (D.c * (1-D.c) + (-1))))) = 0)
    (h0 : f 6 * D.c + (f 5 * D.d + (f 3 * (1-D.c) + (f 2 * D.g + (D.a * (1-D.a) + (-1))))) = 0)
    (h4 : f 53 * D.a + (f 49 * (1-D.a) + (D.c * D.g + (D.d * (1-D.c) + (-1)))) = 0)
    (h1 : f 13 * D.c + (f 10 * (1-D.c) + (D.d * (1-D.a) + (D.a * D.e + (-1)))) = 0)
    (h3 : D.c * D.e + (D.d * D.g + (D.a * (1-D.c) + (-1))) = 0)
    (h2 : D.c * (1-D.a) + (D.d * D.e + (D.a * D.g + (-1))) = 0)
    : False := by
  have ha : ∀ r ∈ [w34p177r5,w34p177r0,w34p177r4,w34p177r1,w34p177r3,w34p177r2], Allowed D.base (literal f) r := by
    intro t ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mctH.add D.rep_mIH.neg).init (f := literal f)) D.rep_mbH (hf 77)) D.rep_meH (hf 78)) D.rep_maH (hf 81)) D.rep_mdH (hf 82)) (by decide) h5
    · exact finish (addChoice (addChoice (addChoice (addChoice ((D.rep_mabL.add D.rep_mIL.neg).init (f := literal f)) D.rep_mgL (hf 2)) D.rep_mtL (hf 3)) D.rep_mdL (hf 5)) D.rep_mcL (hf 6)) (by decide) h0
    · exact finish (addChoice (addChoice ((D.rep_mcg.add (D.rep_mdt.add D.rep_mI.neg)).init (f := literal f)) D.rep_mb (hf 49)) D.rep_ma (hf 53)) (by decide) h4
    · exact finish (addChoice (addChoice ((D.rep_mdb.add (D.rep_mae.add D.rep_mI.neg)).init (f := literal f)) D.rep_mt (hf 10)) D.rep_mc (hf 13)) (by decide) h1
    · exact finish ((D.rep_mce.add (D.rep_mdg.add (D.rep_mat.add D.rep_mI.neg))).init (f := literal f)) (by decide) h3
    · exact finish ((D.rep_mcb.add (D.rep_mde.add (D.rep_mag.add D.rep_mI.neg))).init (f := literal f)) (by decide) h2
  exact w34p177 D f hf (w34p177ban D f ⟨ha,hd,hp,hs⟩) h2 h3 h1 h4 h0 h5

end Letac.Wide
