module

public import LetacRolls.Table01
public import LetacRolls.Table02
public import LetacRolls.Table03
public import LetacRolls.Table04
public import LetacRolls.Table05
public import LetacRolls.Table06
public import LetacRolls.Table07
public import LetacRolls.Table08
public import LetacRolls.Table09
public import LetacRolls.Table10
public import LetacRolls.Table11
public import LetacRolls.Table12
public import LetacRolls.Table13
public import LetacRolls.Table14
public import LetacRolls.Table15
public import LetacRolls.Table16
public import LetacRolls.Table17
public import LetacRolls.Table18
public import LetacRolls.Table19
public import LetacRolls.Table20
public import LetacRolls.Table21
public import LetacRolls.Table22
public import LetacRolls.Table23
public import LetacRolls.Table24
public import LetacRolls.Table25
public import LetacRolls.Table26
public import LetacRolls.Table27
public import LetacRolls.Table28
public import LetacRolls.Table29
public import LetacRolls.Table30
public import LetacRolls.Table31
public import LetacRolls.Table32
public import LetacRolls.Table33
public import LetacRolls.Table34
public import LetacRolls.Table35
public import LetacRolls.Table36
public import LetacRolls.Table37
public import LetacRolls.Table38
public import LetacRolls.Table39
public import LetacRolls.Table40
public import LetacRolls.Table41
public import LetacRolls.Table42
public import LetacRolls.Table43
public import LetacRolls.Table44
public import LetacRolls.Table45
public import LetacRolls.Table46
public import LetacRolls.Table47
public import LetacRolls.Table48
public import LetacRolls.Table49
public import LetacRolls.Table50
public import LetacRolls.Table51
public import LetacRolls.Table52
public import LetacRolls.Table53
public import LetacRolls.Table54
public import LetacRolls.Table55
public import LetacRolls.Table56
public import LetacRolls.Table57
public import LetacRolls.Table58
public import LetacRolls.Table59
public import LetacRolls.Table60
public import LetacRolls.Table61
public import LetacRolls.Table62
public import LetacRolls.Table63
public import LetacRolls.Table64
public import LetacRolls.Table65
public import LetacRolls.Table66
public import LetacRolls.Table67
public import LetacRolls.Table68
public import LetacRolls.Table69
public import LetacRolls.Table70
public import LetacRolls.Table71
public import LetacRolls.Table72
public import LetacRolls.Table73
public import LetacRolls.Table74
public import LetacRolls.Table75
public import LetacRolls.Table76
public import LetacRolls.Table77
public import LetacRolls.Table78
public import LetacRolls.Table79
public import LetacRolls.Table80

@[expose] public section
namespace Letac.Rolls
set_option maxHeartbeats 4000000

theorem third0 : complete ⟨-1,2,0,0,0⟩ := by
  apply byList (P:=settled ⟨-1,2,0,0,0⟩) (xs:=fourths ⟨-1,2,0,0,0⟩) [⟨0,0,1,0,0⟩,⟨0,2,-2,0,0⟩,⟨1,-2,1,0,0⟩,⟨1,-2,2,0,0⟩,⟨1,-1,1,0,0⟩,⟨1,0,-2,0,0⟩,⟨1,0,-1,0,0⟩,⟨1,1,-2,0,0⟩,⟨1,2,-4,0,0⟩,⟨2,-3,1,0,0⟩,⟨2,-1,-2,0,0⟩]
  · decide +kernel
  exact ⟨table01,
    table02,
    table03,
    table04,
    table05,
    table06,
    table07,
    table08,
    table09,
    table10,
    table11,
    trivial⟩

theorem third1 : complete ⟨0,0,1,0,0⟩ := by
  apply byList (P:=settled ⟨0,0,1,0,0⟩) (xs:=fourths ⟨0,0,1,0,0⟩) [⟨0,0,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨0,1,0,0,0⟩,⟨0,1,-1,0,0⟩,⟨0,1,0,-1,0⟩,⟨1,-2,0,0,0⟩,⟨1,-2,1,0,0⟩,⟨1,-2,2,0,0⟩,⟨1,-1,-1,0,0⟩,⟨1,-1,0,-1,0⟩,⟨1,-1,1,0,0⟩,⟨1,-1,1,-1,0⟩,⟨1,0,-2,0,0⟩,⟨1,0,-1,0,0⟩,⟨1,0,-1,-1,0⟩,⟨1,0,0,-2,0⟩,⟨1,0,0,-1,0⟩]
  · decide +kernel
  exact ⟨table12,
    table13,
    table14,
    table15,
    table16,
    table17,
    table18,
    table19,
    table20,
    table21,
    table22,
    table23,
    table24,
    table25,
    table26,
    table27,
    table28,
    trivial⟩

theorem third2 : complete ⟨0,1,0,0,0⟩ := by
  apply byList (P:=settled ⟨0,1,0,0,0⟩) (xs:=fourths ⟨0,1,0,0,0⟩) [⟨0,0,1,0,0⟩,⟨0,1,-1,0,0⟩,⟨1,-2,1,0,0⟩,⟨1,-2,2,0,0⟩,⟨1,-1,-1,0,0⟩,⟨1,-1,1,0,0⟩,⟨1,0,-2,0,0⟩,⟨1,0,-1,0,0⟩]
  · decide +kernel
  exact ⟨table29,
    table30,
    table31,
    table32,
    table33,
    table34,
    table35,
    table36,
    trivial⟩

theorem third3 : complete ⟨1,-2,0,0,0⟩ := by
  apply byList (P:=settled ⟨1,-2,0,0,0⟩) (xs:=fourths ⟨1,-2,0,0,0⟩) [⟨0,0,1,0,0⟩,⟨0,0,2,0,0⟩,⟨0,1,1,0,0⟩,⟨0,1,2,0,0⟩,⟨1,-2,1,0,0⟩,⟨1,-2,2,0,0⟩,⟨1,-2,3,0,0⟩,⟨1,-2,4,0,0⟩,⟨1,-1,1,0,0⟩,⟨1,-1,2,0,0⟩]
  · decide +kernel
  exact ⟨table37,
    table38,
    table39,
    table40,
    table41,
    table42,
    table43,
    table44,
    table45,
    table46,
    trivial⟩

theorem third4 : complete ⟨1,-2,1,0,0⟩ := by
  apply byList (P:=settled ⟨1,-2,1,0,0⟩) (xs:=fourths ⟨1,-2,1,0,0⟩) [⟨0,0,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨-1,3,-1,0,0⟩,⟨-1,4,-2,0,0⟩,⟨0,0,1,0,0⟩,⟨0,0,2,-1,0⟩,⟨0,1,0,0,0⟩,⟨0,1,-1,0,0⟩,⟨0,1,1,-1,0⟩,⟨0,2,-1,0,0⟩,⟨1,-2,0,0,0⟩,⟨1,-2,2,0,0⟩,⟨1,-2,2,-1,0⟩,⟨1,-2,3,-1,0⟩,⟨1,-2,4,-2,0⟩,⟨1,-1,1,0,0⟩,⟨1,-1,2,-1,0⟩]
  · decide +kernel
  exact ⟨table47,
    table48,
    table49,
    table50,
    table51,
    table52,
    table53,
    table54,
    table55,
    table56,
    table57,
    table58,
    table59,
    table60,
    table61,
    table62,
    table63,
    trivial⟩

theorem third5 : complete ⟨1,-1,1,0,0⟩ := by
  apply byList (P:=settled ⟨1,-1,1,0,0⟩) (xs:=fourths ⟨1,-1,1,0,0⟩) [⟨0,0,0,0,0⟩,⟨-1,2,0,0,0⟩,⟨-1,2,-2,0,0⟩,⟨-1,2,-1,0,0⟩,⟨0,0,-1,0,0⟩,⟨0,0,0,-1,0⟩,⟨0,0,1,0,0⟩,⟨0,0,1,-1,0⟩,⟨0,1,0,0,0⟩,⟨0,1,-1,0,0⟩,⟨1,-2,0,0,0⟩,⟨1,-2,1,0,0⟩,⟨1,-2,1,-1,0⟩,⟨1,-2,2,0,0⟩,⟨1,-2,2,-2,0⟩,⟨1,-2,2,-1,0⟩,⟨1,-1,1,-1,0⟩]
  · decide +kernel
  exact ⟨table64,
    table65,
    table66,
    table67,
    table68,
    table69,
    table70,
    table71,
    table72,
    table73,
    table74,
    table75,
    table76,
    table77,
    table78,
    table79,
    table80,
    trivial⟩

theorem classified : ∀ c ∈ thirds, complete c := by
  apply byList (P:=complete) (xs:=thirds) [⟨-1,2,0,0,0⟩,⟨0,0,1,0,0⟩,⟨0,1,0,0,0⟩,⟨1,-2,0,0,0⟩,⟨1,-2,1,0,0⟩,⟨1,-1,1,0,0⟩]
  · decide +kernel
  exact ⟨third0,
    third1,
    third2,
    third3,
    third4,
    third5,
    trivial⟩

end Letac.Rolls
