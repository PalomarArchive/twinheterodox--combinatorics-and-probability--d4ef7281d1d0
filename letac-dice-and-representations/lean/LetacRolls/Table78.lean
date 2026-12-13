module

public import LetacRolls.Dispatch

@[expose] public section
namespace Letac.Rolls

set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

/-- The two extra weights are specified in ascending powers of the first
die's lighter weight. Zero denotes an absent fourth class. -/
theorem table78 : settled ⟨1,-1,1,0,0⟩ ⟨1,-2,2,-2,0⟩ := by
  apply byList (P:=handled ⟨1,-1,1,0,0⟩ ⟨1,-2,2,-2,0⟩) (xs:=shortlist ⟨1,-1,1,0,0⟩ ⟨1,-2,2,-2,0⟩) []
  · decide +kernel
  exact trivial

end Letac.Rolls
