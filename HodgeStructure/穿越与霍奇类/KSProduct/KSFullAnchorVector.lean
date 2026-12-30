import KSFullAnchorPoint

namespace KSAnchor
open CategoryTheory HomologicalComplex
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSJet (Cat Object)
open KSPin (R evaluate)
variable {p : V} {K L : Object p} {i : ℤ}

open KSRegular (Model)
open KSLevel (Weight)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {A : Weight M} {X : V → M →+ M}
    {T : Model N} {C : Weight N} {Y : V → N →+ N}

def fixed (A : Weight M) (X : V → M →+ M) (p : V) (i : ℤ) :=
  ∃ x : M, x ∈ A i ∧ (∀ z, X z x=0) ∧ ¬∃ y, X p y=x

theorem contract (r : KSDeflate.Retract S A X T C Y) (s : fixed C Y p i) : fixed A X p i := by
  obtain ⟨x,t,e,n⟩ := s
  have g := (r.backward.graded p).degree i _ t
  rw [add_zero] at g
  refine ⟨r.ι x,g,fun z => ?_,?_⟩
  · rw [r.sec,e,map_zero]
  rintro ⟨y,w⟩
  exact n ⟨r.π y,by rw [←r.pro,w,r.split]⟩

theorem substitute (u : V → V) (s : fixed A X (u p) i) : fixed A (X ∘ u) p i := by
  obtain ⟨x,m,e,n⟩ := s
  exact ⟨x,m,fun z => e (u z),n⟩

theorem separate (u : KSSections.Complex S A X) (x : M) (n : ¬∃ y, X p y=x) :
    ∃ f : M →ₗ[ℂ] ℂ, f x = 1 ∧ ∀ y, f (X p y)=0 := by
  let d : M →ₗ[ℂ] M :=
    { toFun := X p
      map_add' := map_add (X p)
      map_smul' := u.analytic.scales p }
  let v := LinearMap.range d
  have t : v.mkQ x ≠ 0 := by
    intro a
    exact n ((Submodule.Quotient.mk_eq_zero v).mp a)
  obtain ⟨f,h⟩ := Module.Projective.exists_dual_eq_one ℂ t
  refine ⟨f.comp v.mkQ,h,?_⟩
  intro y
  have q : v.mkQ (X p y)=0 := (Submodule.Quotient.mk_eq_zero v).mpr ⟨y,rfl⟩
  rw [LinearMap.comp_apply,q,map_zero]

end
end KSAnchor