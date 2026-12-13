module

public import Letac.ThroughSix
public import Letac.ThreeFourPartition
public import Letac.TwoFivePartition
public import Letac.Basis34P0
public import Letac.Basis25P0

@[expose] public section
namespace Letac

theorem no_two_five : excludes 2 5 := by
  intro A B h ha hb
  obtain ⟨_,_,_,_,_,_,_,s⟩ := Wide.makeTwoFive h ha hb
  exact s.cover s.case0

theorem no_three_four : excludes 3 4 := by
  intro A B h ha hb
  obtain ⟨_,_,_,_,_,_,_,s⟩ := Wide.makeThreeFour h ha hb
  exact s.cover s.case0

/-- With at most seven lighter labels in all, both dice are fair. -/
theorem fairness : seven := seven_of_last_two no_two_five no_three_four

end Letac
