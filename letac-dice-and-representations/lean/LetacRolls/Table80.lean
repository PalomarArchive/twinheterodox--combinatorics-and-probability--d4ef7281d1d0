module

public import LetacRolls.Dispatch

@[expose] public section
namespace Letac.Rolls

set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

/-- The two extra weights are specified in ascending powers of the first
die's lighter weight. Zero denotes an absent fourth class. -/
theorem table80 : settled ⟨1,-1,1,0,0⟩ ⟨1,-1,1,-1,0⟩ := by
  apply byList (P:=handled ⟨1,-1,1,0,0⟩ ⟨1,-1,1,-1,0⟩) (xs:=shortlist ⟨1,-1,1,0,0⟩ ⟨1,-1,1,-1,0⟩) [⟨-1,0,-1,1,0⟩,⟨-1,1,-2,1,0⟩,⟨-1,1,-1,-1,1⟩,⟨-1,1,-1,1,1⟩,⟨-1,1,0,0,1⟩,⟨-1,1,0,1,0⟩,⟨-1,1,1,-1,1⟩,⟨-1,2,-1,1,0⟩,⟨-1,2,0,1,0⟩,⟨1,-3,1,-1,1⟩,⟨1,-3,2,-2,1⟩,⟨1,-3,3,-3,1⟩,⟨1,-3,3,-1,1⟩,⟨1,-2,2,-1,1⟩,⟨1,0,0,1,0⟩,⟨1,0,1,1,0⟩]
  · decide +kernel
  exact ⟨Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else if x=7 then -1 else 0)
        (fun x y ↦ if x=2 ∧ y=4 then 1 else if x=2 ∧ y=5 then 1 else if x=2 ∧ y=7 then 1 else if x=3 ∧ y=6 then 1 else if x=4 ∧ y=7 then 1 else 0), 5, by decide +kernel⟩,
    Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else if x=7 then -1 else 0)
        (fun x y ↦ if x=2 ∧ y=5 then 1 else if x=2 ∧ y=7 then 1 else if x=3 ∧ y=6 then 1 else if x=6 ∧ y=7 then 1 else 0), 5, by decide +kernel⟩,
    Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else if x=7 then -1 else 0)
        (fun x y ↦ if x=2 ∧ y=2 then -1 else if x=2 ∧ y=5 then 1 else if x=2 ∧ y=7 then 1 else if x=3 ∧ y=6 then 1 else 0), 5, by decide +kernel⟩,
    Or.inr ⟨scoreOf (fun x ↦ if x=7 then -1 else 0)
        (fun x y ↦ if x=3 ∧ y=3 then -1 else if x=3 ∧ y=6 then 1 else if x=3 ∧ y=7 then 1 else 0), 6, by decide +kernel⟩,
    Or.inr ⟨scoreOf (fun x ↦ if x=7 then -1 else 0)
        (fun x y ↦ if x=3 ∧ y=6 then 1 else if x=3 ∧ y=7 then 1 else 0), 6, by decide +kernel⟩,
    Or.inr ⟨scoreOf (fun x ↦ if x=7 then -1 else 0)
        (fun x y ↦ if x=3 ∧ y=5 then 1 else if x=3 ∧ y=6 then 1 else if x=4 ∧ y=7 then 1 else 0), 6, by decide +kernel⟩,
    Or.inr ⟨scoreOf (fun x ↦ if x=3 then -1 else if x=7 then -1 else 0)
        (fun x y ↦ if x=1 ∧ y=7 then 1 else if x=3 ∧ y=6 then 1 else 0), 7, by decide +kernel⟩,
    Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else if x=7 then -1 else 0)
        (fun x y ↦ if x=2 ∧ y=5 then 1 else if x=3 ∧ y=6 then 1 else if x=4 ∧ y=6 then 1 else if x=5 ∧ y=7 then 1 else if x=6 ∧ y=7 then 1 else 0), 2, by decide +kernel⟩,
    Or.inr ⟨scoreOf (fun x ↦ if x=7 then -1 else 0)
        (fun x y ↦ if x=3 ∧ y=6 then 1 else if x=5 ∧ y=7 then 1 else 0), 3, by decide +kernel⟩,
    Or.inr ⟨scoreOf (fun x ↦ if x=7 then -1 else 0)
        (fun x y ↦ if x=3 ∧ y=6 then 1 else if x=4 ∧ y=4 then -1 else if x=4 ∧ y=7 then 1 else 0), 3, by decide +kernel⟩,
    Or.inr ⟨scoreOf (fun x ↦ if x=7 then -1 else 0)
        (fun x y ↦ if x=3 ∧ y=6 then 1 else if x=4 ∧ y=7 then 1 else 0), 3, by decide +kernel⟩,
    Or.inr ⟨scoreOf (fun x ↦ if x=7 then -1 else 0)
        (fun x y ↦ if x=3 ∧ y=6 then 1 else if x=6 ∧ y=6 then -1 else if x=6 ∧ y=7 then 1 else 0), 3, by decide +kernel⟩,
    Or.inr ⟨scoreOf (fun x ↦ if x=7 then -1 else 0)
        (fun x y ↦ if x=3 ∧ y=6 then 1 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=7 then 1 else 0), 3, by decide +kernel⟩,
    Or.inr ⟨scoreOf (fun x ↦ if x=7 then -1 else 0)
        (fun x y ↦ if x=3 ∧ y=6 then 1 else if x=5 ∧ y=7 then 1 else 0), 3, by decide +kernel⟩,
    Or.inr ⟨scoreOf (fun x ↦ if x=5 then -1 else if x=6 then -1 else if x=7 then -1 else 0)
        (fun x y ↦ if x=1 ∧ y=4 then 1 else if x=1 ∧ y=7 then 1 else if x=2 ∧ y=5 then 1 else if x=2 ∧ y=7 then 1 else if x=3 ∧ y=6 then 1 else 0), 4, by decide +kernel⟩,
    Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else if x=7 then -1 else 0)
        (fun x y ↦ if x=2 ∧ y=5 then 1 else if x=2 ∧ y=7 then 1 else if x=3 ∧ y=6 then 1 else 0), 5, by decide +kernel⟩,
    trivial⟩

end Letac.Rolls
