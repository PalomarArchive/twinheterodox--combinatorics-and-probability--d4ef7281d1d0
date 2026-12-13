module

public import LetacRolls.Palette

@[expose] public section
namespace Letac.Rolls
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def long08 : List Palette := [
  ((-1, 2, 0), (0, 0, 1), (0, 1, 1)),
  ((-1, 2, 0), (0, 0, 1), (0, 2, 0)),
  ((-1, 2, 0), (0, 0, 1), (0, 2, -1)),
  ((-1, 2, 0), (0, 0, 1), (1, -2, 0)),
  ((-1, 2, 0), (0, 0, 1), (1, -2, 1)),
  ((-1, 2, 0), (0, 0, 1), (1, -2, 2)),
  ((-1, 2, 0), (0, 0, 1), (1, -1, 1)),
  ((-1, 2, 0), (0, 1, 0), (1, -1, 1)),
  ((-1, 2, 0), (0, 1, 1), (1, -2, 0)),
  ((-1, 2, 0), (0, 1, 1), (1, -1, 1))]

theorem long08_ok : batch long08 :=
  ⟨exclusion (p:=cubic ((-1, 2, 0):Triple)) (c:=quadratic ((0, 0, 1):Triple)) (d:=quadratic ((0, 1, 1):Triple))
    ⟨5,2,1⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -2 else if x=7 then -3 else 0)
      (fun x y ↦ if x=2 ∧ y=2 then -1 else if x=2 ∧ y=5 then 2 else if x=3 ∧ y=5 then 2 else if x=3 ∧ y=6 then 1 else if x=4 ∧ y=4 then -2 else if x=4 ∧ y=6 then 2 else if x=4 ∧ y=7 then 2 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=7 then 1 else 0), 2, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 2, 0):Triple)) (c:=quadratic ((0, 0, 1):Triple)) (d:=quadratic ((0, 2, 0):Triple))
    ⟨5,2,1⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=1 then -1 else if x=2 then -3 else if x=5 then -2 else if x=6 then -2 else if x=7 then -2 else 0)
      (fun x y ↦ if x=1 ∧ y=2 then 3 else if x=1 ∧ y=4 then 2 else if x=2 ∧ y=2 then -2 else if x=2 ∧ y=5 then 3 else if x=3 ∧ y=6 then 5 else if x=4 ∧ y=4 then -2 else if x=4 ∧ y=6 then 2 else if x=5 ∧ y=5 then -2 else if x=5 ∧ y=6 then 2 else if x=5 ∧ y=7 then 2 else if x=6 ∧ y=7 then 2 else 0), 3, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 2, 0):Triple)) (c:=quadratic ((0, 0, 1):Triple)) (d:=quadratic ((0, 2, -1):Triple))
    ⟨5,2,1⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=1 then -1 else if x=5 then -1 else if x=7 then -2 else 0)
      (fun x y ↦ if x=1 ∧ y=4 then 1 else if x=1 ∧ y=5 then 1 else if x=2 ∧ y=2 then -1 else if x=2 ∧ y=5 then 1 else if x=3 ∧ y=6 then 1 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=7 then 2 else if x=6 ∧ y=6 then -1 else if x=6 ∧ y=7 then 1 else 0), 3, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 2, 0):Triple)) (c:=quadratic ((0, 0, 1):Triple)) (d:=quadratic ((1, -2, 0):Triple))
    ⟨7,3,1⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=3 then -1 else if x=6 then -1 else if x=7 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=5 then 1 else if x=2 ∧ y=7 then 2 else if x=3 ∧ y=4 then 1 else if x=4 ∧ y=4 then -1 else if x=4 ∧ y=6 then 1 else 0), 5, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 2, 0):Triple)) (c:=quadratic ((0, 0, 1):Triple)) (d:=quadratic ((1, -2, 1):Triple))
    ⟨5,2,1⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -3 else 0)
      (fun x y ↦ if x=2 ∧ y=4 then 3 else if x=2 ∧ y=5 then 1 else if x=2 ∧ y=7 then 3 else if x=4 ∧ y=4 then -3 else if x=4 ∧ y=6 then 3 else 0), 7, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 2, 0):Triple)) (c:=quadratic ((0, 0, 1):Triple)) (d:=quadratic ((1, -2, 2):Triple))
    ⟨5,2,1⟩ (by decide +kernel) (Or.inl (by decide +kernel)),
  exclusion (p:=cubic ((-1, 2, 0):Triple)) (c:=quadratic ((0, 0, 1):Triple)) (d:=quadratic ((1, -1, 1):Triple))
    ⟨5,2,1⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -4 else 0)
      (fun x y ↦ if x=2 ∧ y=4 then 4 else if x=2 ∧ y=5 then 1 else if x=2 ∧ y=7 then 4 else if x=4 ∧ y=4 then -4 else if x=4 ∧ y=6 then 4 else 0), 7, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 2, 0):Triple)) (c:=quadratic ((0, 1, 0):Triple)) (d:=quadratic ((1, -1, 1):Triple))
    ⟨4,2,1⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=7 then -1 else 0)
      (fun x y ↦ if x=3 ∧ y=5 then 1 else if x=6 ∧ y=6 then -1 else if x=6 ∧ y=7 then 1 else 0), 3, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 2, 0):Triple)) (c:=quadratic ((0, 1, 1):Triple)) (d:=quadratic ((1, -2, 0):Triple))
    ⟨3,1,0⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=6 then 1 else if x=5 ∧ y=6 then 1 else if x=6 ∧ y=7 then 1 else 0), 7, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 2, 0):Triple)) (c:=quadratic ((0, 1, 1):Triple)) (d:=quadratic ((1, -1, 1):Triple))
    ⟨3,1,0⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=7 then 1 else if x=4 ∧ y=6 then 1 else 0), 2, by decide +kernel⟩),
  trivial⟩

end Letac.Rolls
