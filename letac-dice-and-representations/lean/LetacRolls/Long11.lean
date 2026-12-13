module

public import LetacRolls.Palette

@[expose] public section
namespace Letac.Rolls
set_option maxHeartbeats 60000000
set_option maxRecDepth 8192

def long11 : List Palette := [
  ((-1, 3, -2), (1, -2, 0), (1, -1, 1)),
  ((-1, 3, -2), (1, -2, 1), (1, -2, 2)),
  ((-1, 3, -2), (1, -2, 1), (1, -1, 1)),
  ((-1, 3, -2), (1, -2, 2), (1, -1, 1)),
  ((-1, 3, -1), (-1, 3, 0), (1, -1, 1)),
  ((-1, 3, -1), (-1, 4, 0), (1, -1, 1)),
  ((-1, 3, -1), (0, 0, 1), (1, -1, 1)),
  ((-1, 3, -1), (0, 1, 1), (1, -1, 1)),
  ((-1, 3, -1), (0, 2, 0), (1, -1, 1)),
  ((-1, 3, -1), (1, -2, 0), (1, -1, 1))]

theorem long11_ok : batch long11 :=
  ⟨exclusion (p:=cubic ((-1, 3, -2):Triple)) (c:=quadratic ((1, -2, 0):Triple)) (d:=quadratic ((1, -1, 1):Triple))
    ⟨3,1,0⟩ (by decide +kernel) (Or.inl (by decide +kernel)),
  exclusion (p:=cubic ((-1, 3, -2):Triple)) (c:=quadratic ((1, -2, 1):Triple)) (d:=quadratic ((1, -2, 2):Triple))
    ⟨3,1,0⟩ (by decide +kernel) (Or.inl (by decide +kernel)),
  exclusion (p:=cubic ((-1, 3, -2):Triple)) (c:=quadratic ((1, -2, 1):Triple)) (d:=quadratic ((1, -1, 1):Triple))
    ⟨3,1,0⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=4 then 1 else if x=2 ∧ y=5 then 1 else if x=4 ∧ y=4 then -1 else if x=4 ∧ y=6 then 1 else 0), 2, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 3, -2):Triple)) (c:=quadratic ((1, -2, 2):Triple)) (d:=quadratic ((1, -1, 1):Triple))
    ⟨3,1,0⟩ (by decide +kernel) (Or.inl (by decide +kernel)),
  exclusion (p:=cubic ((-1, 3, -1):Triple)) (c:=quadratic ((-1, 3, 0):Triple)) (d:=quadratic ((1, -1, 1):Triple))
    ⟨5,2,1⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=7 then 1 else if x=6 ∧ y=7 then 1 else if x=7 ∧ y=7 then -1 else 0), 2, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 3, -1):Triple)) (c:=quadratic ((-1, 4, 0):Triple)) (d:=quadratic ((1, -1, 1):Triple))
    ⟨5,2,1⟩ (by decide +kernel) (Or.inl (by decide +kernel)),
  exclusion (p:=cubic ((-1, 3, -1):Triple)) (c:=quadratic ((0, 0, 1):Triple)) (d:=quadratic ((1, -1, 1):Triple))
    ⟨6,2,1⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else if x=7 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=5 then 1 else if x=3 ∧ y=5 then 1 else if x=4 ∧ y=4 then -1 else if x=4 ∧ y=6 then 1 else if x=4 ∧ y=7 then 1 else 0), 2, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 3, -1):Triple)) (c:=quadratic ((0, 1, 1):Triple)) (d:=quadratic ((1, -1, 1):Triple))
    ⟨4,1,0⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=5 then 1 else if x=2 ∧ y=7 then 1 else if x=5 ∧ y=5 then -1 else if x=5 ∧ y=6 then 1 else 0), 2, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 3, -1):Triple)) (c:=quadratic ((0, 2, 0):Triple)) (d:=quadratic ((1, -1, 1):Triple))
    ⟨5,2,1⟩ (by decide +kernel) (Or.inr ⟨scoreOf (fun x ↦ if x=6 then -1 else 0)
      (fun x y ↦ if x=2 ∧ y=7 then 1 else if x=6 ∧ y=7 then 1 else 0), 2, by decide +kernel⟩),
  exclusion (p:=cubic ((-1, 3, -1):Triple)) (c:=quadratic ((1, -2, 0):Triple)) (d:=quadratic ((1, -1, 1):Triple))
    ⟨3,1,-1⟩ (by decide +kernel) (Or.inl (by decide +kernel)),
  trivial⟩

end Letac.Rolls
