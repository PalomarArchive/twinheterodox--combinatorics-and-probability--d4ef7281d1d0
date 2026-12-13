module

public import Letac.WideAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P167

@[expose] public section
noncomputable section
namespace Letac.Wide
open Packed Grid

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

def w25p40r1 : List Pick := [((Quad.plus mcb (Quad.plus mad (Quad.opposite mI))),[])]

def w25p40rules : Rules := []

private def w25p40tree : Tree :=
  .split [.leaf 98313]

private theorem w25p40check : Rejected w25p40rules [w25p40r1] :=
  certify _ _ w25p40tree (by decide +kernel)

theorem w25p40 (D : Vars) (f : ℕ → ℝ) (_hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban (literal f) w25p40rules)
    (h1 : D.c * (1-D.a) + (D.a * D.d + (-1)) = 0)
    : False := by
  apply w25p40check D (literal f) hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact finish ((D.rep_mcb.add (D.rep_mad.add D.rep_mI.neg)).init (f := literal f)) (by decide) h1

end Letac.Wide
