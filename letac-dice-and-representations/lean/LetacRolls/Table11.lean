module

public import LetacRolls.Dispatch

@[expose] public section
namespace Letac.Rolls

set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

/-- The two extra weights are specified in ascending powers of the first
die's lighter weight. Zero denotes an absent fourth class. -/
theorem table11 : settled ⟨-1,2,0,0,0⟩ ⟨2,-1,-2,0,0⟩ := by
  apply byList (P:=handled ⟨-1,2,0,0,0⟩ ⟨2,-1,-2,0,0⟩) (xs:=shortlist ⟨-1,2,0,0,0⟩ ⟨2,-1,-2,0,0⟩) []
  · decide +kernel
  exact trivial

end Letac.Rolls
