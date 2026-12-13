module

public import LetacRolls.Palette

@[expose] public section
namespace Letac.Rolls
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def long05 : List Palette := [
  ((-1, 1, 1), (0, 0, 1), (1, -2, 1)),
  ((-1, 1, 1), (0, 0, 1), (1, -2, 2)),
  ((-1, 1, 1), (0, 0, 1), (1, -1, 1)),
  ((-1, 1, 1), (0, 0, 1), (1, 0, -2)),
  ((-1, 1, 1), (0, 0, 1), (1, 0, -1)),
  ((-1, 1, 1), (0, 1, 0), (1, -1, -1)),
  ((-1, 1, 1), (0, 1, 0), (1, -1, 1)),
  ((-1, 1, 2), (-1, 2, 2), (0, 0, 1)),
  ((-1, 1, 2), (0, 0, 1), (0, 1, 1)),
  ((-1, 1, 2), (0, 1, 0), (1, -1, -1))]

theorem long05_ok : batch long05 :=
  ⟨exclusion (p:=cubic ((-1, 1, 1):Triple)) (c:=quadratic ((0, 0, 1):Triple)) (d:=quadratic ((1, -2, 1):Triple))
    ⟨4,2,1⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -2 else 0)
      (fun x y ↦ if x=2 ∧ y=4 then 2 else if x=2 ∧ y=5 then 1 else if x=2 ∧ y=7 then 2 else 0), 7, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 1, 1):Triple)) (c:=quadratic ((0, 0, 1):Triple)) (d:=quadratic ((1, -2, 2):Triple))
    ⟨4,2,1⟩ (by decide +kernel) (Or.inl (by decide +kernel)),
  exclusion (p:=cubic ((-1, 1, 1):Triple)) (c:=quadratic ((0, 0, 1):Triple)) (d:=quadratic ((1, -1, 1):Triple))
    ⟨4,2,1⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=4 then 1 else if x=2 ∧ y=5 then 1 else if x=2 ∧ y=7 then 1 else if x=4 ∧ y=6 then 1 else 0), 6, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 1, 1):Triple)) (c:=quadratic ((0, 0, 1):Triple)) (d:=quadratic ((1, 0, -2):Triple))
    ⟨5,3,1⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=5 then 1 else if x=4 ∧ y=6 then 1 else if x=6 ∧ y=7 then 1 else 0), 5, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 1, 1):Triple)) (c:=quadratic ((0, 0, 1):Triple)) (d:=quadratic ((1, 0, -1):Triple))
    ⟨4,2,1⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=5 then 1 else if x=4 ∧ y=6 then 1 else if x=6 ∧ y=7 then 1 else 0), 5, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 1, 1):Triple)) (c:=quadratic ((0, 1, 0):Triple)) (d:=quadratic ((1, -1, -1):Triple))
    ⟨5,3,1⟩ (by decide +kernel) (Or.inl (by decide +kernel)),
  exclusion (p:=cubic ((-1, 1, 1):Triple)) (c:=quadratic ((0, 1, 0):Triple)) (d:=quadratic ((1, -1, 1):Triple))
    ⟨3,2,1⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=7 then -1 else 0)
      (fun x y ↦ if x=3 ∧ y=5 then 1 else if x=6 ∧ y=6 then -1 else if x=6 ∧ y=7 then 1 else 0), 3, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 1, 2):Triple)) (c:=quadratic ((-1, 2, 2):Triple)) (d:=quadratic ((0, 0, 1):Triple))
    ⟨5,2,1⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=1 then -4 else if x=5 then -4 else if x=6 then -25 else if x=7 then -2 else 0)
      (fun x y ↦ if x=1 ∧ y=3 then -2 else if x=1 ∧ y=4 then 4 else if x=1 ∧ y=5 then 4 else if x=1 ∧ y=7 then -2 else if x=2 ∧ y=2 then -13 else if x=2 ∧ y=3 then -2 else if x=2 ∧ y=4 then 5 else if x=2 ∧ y=6 then 17 else if x=2 ∧ y=7 then 8 else if x=3 ∧ y=3 then -4 else if x=3 ∧ y=4 then 2 else if x=3 ∧ y=5 then 6 else if x=4 ∧ y=6 then 14 else if x=4 ∧ y=7 then 2 else if x=5 ∧ y=6 then 19 else if x=6 ∧ y=7 then 1 else if x=7 ∧ y=7 then -4 else 0), 6, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 1, 2):Triple)) (c:=quadratic ((0, 0, 1):Triple)) (d:=quadratic ((0, 1, 1):Triple))
    ⟨5,2,1⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=1 then -1 else if x=5 then -3 else 0)
      (fun x y ↦ if x=1 ∧ y=4 then 3 else if x=1 ∧ y=5 then 3 else if x=2 ∧ y=5 then 1 else if x=5 ∧ y=7 then 1 else 0), 8, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 1, 2):Triple)) (c:=quadratic ((0, 1, 0):Triple)) (d:=quadratic ((1, -1, -1):Triple))
    ⟨4,2,1⟩ (by decide +kernel) (Or.inl (by decide +kernel)),
  trivial⟩

end Letac.Rolls
