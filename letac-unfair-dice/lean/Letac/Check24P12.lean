module

public import Letac.GridAtoms
-- Bound concurrent certificate checks on a clean build.
import Letac.Basis34P180

@[expose] public section
noncomputable section
namespace Letac.Grid
open Packed

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def g24p12r1 : List Pick := [((Quad.plus mcb (Quad.plus mad (Quad.opposite mI))),[])]

def g24p12rules : Rules := []

private def g24p12tree : Tree :=
  .split [.leaf 24580]

private theorem g24p12check : Refuted g24p12rules [g24p12r1] :=
  Grid.certified _ _ g24p12tree (by decide +kernel)

theorem g24p12 (D : Vars) (f : ℕ → ℝ) (_hf : ∀ i, f i = 0 ∨ f i = 1) (hb : Ban f g24p12rules)
    (h1 : D.c * (1-D.a) + (D.a * D.d + (-1)) = 0)
    : False := by
  apply g24p12check D f hb
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl
  · exact ((D.rep_mcb.add (D.rep_mad.add D.rep_mI.neg)).init (f := f)).finish (by decide) h1

end Letac.Grid
