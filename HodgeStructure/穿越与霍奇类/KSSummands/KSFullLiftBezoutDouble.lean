import KSFullLiftBezoutSingle

namespace KSLiftBezout
open Filter Topology KSUniform KSSpecialize
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSRegular (FiniteAt)
variable {J : Type} {p : V} {ρ : V → V}

open KSSingle (coords)
open KSPlane (reset)

def coupled (z : V) (a b c d : Γ → ℂ) : Prop :=
  ∀ j, (coords false (reset j z)).1 * a j + (coords false (reset j z)).2 * b j +
    ((coords true (reset j z)).1 * c j + (coords true (reset j z)).2 * d j)=1

theorem two (h : both p=∅) :
    ∃ a b c d : Family Γ, ∀ᶠ z in 𝓝 0,
      coupled (z+p) (a.val z) (b.val z) (c.val z) (d.val z) := by
  obtain ⟨v,w,r,s,t⟩ := twoInverse p
  rw [h,empty,sub_zero] at t
  obtain ⟨a,rfl⟩ := lift v
  obtain ⟨b,rfl⟩ := lift w
  obtain ⟨c,rfl⟩ := lift r
  obtain ⟨d,rfl⟩ := lift s
  let F := parameters p false (J:=Γ) Prod.fst
  let G := parameters p true (J:=Γ) Prod.snd
  have t' : germs _ (F.1*a + F.2*b + (G.1*c + G.2*d))=germs _ 1 := by
    simp only [map_add,map_mul,map_one]
    exact t
  refine ⟨a,b,c,d,?_⟩
  filter_upwards [(KSSpecialize.same _ _).mp t'] with z e' j
  have k := e' j
  simp only [map_add,map_mul,map_one] at k
  rw [←KSSpecialize.left p z j,←KSSpecialize.right p z j]
  exact k

end
end KSLiftBezout