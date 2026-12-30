import KSFullClassesArrow

namespace KSClasses
open KSLevel
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {A : Weight M} {B : Weight N} {C : Weight P}
    {D : M →+ M} {E : N →+ N} {L : P →+ P}
    (a : KSLevel.Complex A D) (b : KSLevel.Complex B E) (c : KSLevel.Complex C L)

variable {f : M →+ N} {g : N →+ P} (u : Arrow A B D E f) (v : Arrow B C E L g)

theorem detects (h : KSHit.sees A D E f) : ∃ i, induced a b u i ≠ 0 := by
  obtain ⟨i,x,p,q,r⟩ := h
  let z : cycles a i := ⟨x,p,q⟩
  refine ⟨i,?_⟩
  intro e
  have d := DFunLike.congr_fun e (cls a i z)
  rw [computed,LinearMap.zero_apply,vanishes] at d
  obtain ⟨y,_,w⟩ := d
  exact r ⟨y,w⟩

def joined (i : ℤ) : H a i →ₗ[ℂ] H c (i+1+1) :=
  (induced b c v (i+1)).comp (induced a b u i)

theorem entry (i : ℤ) (z : cycles a i) :
    joined a b c u v i (cls a i z) =
      cls c (i+1+1) (sends b c v (i+1) (sends a b u i z)) := rfl

theorem detectsPair (h : KSHit.sees A D L (g.comp f)) : ∃ i, joined a b c u v i ≠ 0 := by
  obtain ⟨i,x,p,q,r⟩ := h
  let z : cycles a i := ⟨x,p,q⟩
  refine ⟨i,?_⟩
  intro e
  have d := DFunLike.congr_fun e (cls a i z)
  rw [entry,LinearMap.zero_apply,vanishes] at d
  obtain ⟨y,_,w⟩ := d
  exact r ⟨y,w⟩

end
end KSClasses