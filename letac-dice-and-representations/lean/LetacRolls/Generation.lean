module

public import LetacRolls.Reading

@[expose] public section
noncomputable section
namespace Letac.Rolls
open Expr

namespace Tables
variable {p g c d : Expr} {a : ℝ}

theorem present (h : Branch p a) (hg : (c,d) ∈ drawings) (hr : g ∈ residuals c d)
    (hz : g ≠ zero) (he : atReal a g = 0) (hv : valid p c d = true) :
    ordered (table p c d) := by
  have hp : cubic (coeffs p) = p := by
    simp only [cubic,coeffs,← h.n,← h.o]
  obtain ⟨hc,hd,e,f,j⟩ := (h.accept c d).mp hv
  refine ⟨c,d,g,a,hg,hr,hz,he,h.law.basis,?_,?_,h.bounds.1,h.bounds.2,
    hc,hd,e,f,j,h.reduce c,h.reduce d⟩
  · simpa only [table,hp] using h.negative
  simpa only [table,hp] using h.root

theorem restore (h : Branch p a) (q : Expr) (t : Triple)
    (ht : atReal a (quadratic t) = atReal a q) :
    reduced p q = t := by
  have he := (h.equal (u:=quadratic (reduced p q)) (v:=quadratic t)
    rfl rfl rfl rfl).mp ((h.reduce q).trans ht.symm)
  exact congrArg coeffs he

theorem identified (x : Palette) : x ∈ computed ↔ ordered x := by
  simp only [computed,List.mem_flatMap,generate,List.mem_map,List.mem_filter,raw_iff]
  constructor
  · rintro ⟨⟨c,d⟩,hcd,p,⟨⟨g,hg,hz,a,h,he⟩,hv⟩,rfl⟩
    exact present h hcd hg hz he hv
  rintro ⟨c,d,g,a,hcd,hg,hz,he,_,hdis,hroot,h₁,h₂,hc,hd,hu,hv,hw,ht,hs⟩
  have h : Branch (cubic x.1) a := ⟨rfl,rfl,hdis,hroot,h₁,h₂⟩
  refine ⟨(c,d),hcd,cubic x.1,⟨⟨g,hg,hz,a,h,he⟩,
    (h.accept c d).mpr ⟨hc,hd,hu,hv,hw⟩⟩,?_⟩
  change table (cubic x.1) c d = x
  rw [table,restore h c _ ht,restore h d _ hs]
  rfl

end Tables
end Letac.Rolls
