module

public import LetacRolls.Dispatch

@[expose] public section
namespace Letac.Rolls

set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

/-- The two extra weights are specified in ascending powers of the first
die's lighter weight. Zero denotes an absent fourth class. -/
theorem table74 : settled ⟨1,-1,1,0,0⟩ ⟨1,-2,0,0,0⟩ := by
  apply byList (P:=handled ⟨1,-1,1,0,0⟩ ⟨1,-2,0,0,0⟩) (xs:=shortlist ⟨1,-1,1,0,0⟩ ⟨1,-2,0,0,0⟩) [⟨-1,2,-3,1,0⟩,⟨-1,3,-5,1,0⟩,⟨-1,3,-4,1,0⟩]
  · decide +kernel
  exact ⟨Or.inr ⟨scoreOf (fun x ↦ if x=7 then -1 else 0)
        (fun x y ↦ if x=3 ∧ y=4 then 1 else if x=6 ∧ y=7 then 1 else 0), 3, by decide +kernel⟩,
    Or.inr ⟨scoreOf (fun x ↦ if x=7 then -1 else 0)
        (fun x y ↦ if x=3 ∧ y=4 then 1 else if x=6 ∧ y=7 then 1 else 0), 3, by decide +kernel⟩,
    Or.inr ⟨scoreOf (fun x ↦ if x=7 then -1 else 0)
        (fun x y ↦ if x=3 ∧ y=4 then 1 else if x=6 ∧ y=7 then 1 else 0), 3, by decide +kernel⟩,
    trivial⟩

end Letac.Rolls
