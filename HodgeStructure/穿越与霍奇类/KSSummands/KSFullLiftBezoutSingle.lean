import KSFullLocalMoveRetract

namespace KSLiftBezout
open Filter Topology KSUniform KSSpecialize
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSRegular (FiniteAt)
variable {J : Type} {p : V} {ρ : V → V}

def combines (z : V) (b : Bool) (a r : J → ℂ) (u : J → Period) : Prop :=
  ∀ j, (KSBlock.residual z b (u j)).1 * a j + (KSBlock.residual z b (u j)).2 * r j=1

theorem one (b : Bool) (h : labels p b=∅) :
    ∃ a r : Family Period, ∀ᶠ z in 𝓝 0, combines (z+p) b (a.val z) (r.val z) id := by
  obtain ⟨v,w,t⟩ := oneInverse (J:=Period) p b id
  change _=1-e (labels p b) at t
  rw [h,empty,sub_zero] at t
  obtain ⟨a,rfl⟩ := lift v
  obtain ⟨r,rfl⟩ := lift w
  let F := parameters p b (J:=Period) id
  have t' : germs _ (F.1*a + F.2*r)=germs _ 1 := by
    rw [map_add,map_mul,map_mul,map_one]
    exact t
  refine ⟨a,r,?_⟩
  filter_upwards [(KSSpecialize.same _ _).mp t'] with z e' j
  have k := e' j
  rw [map_add,map_mul,map_mul,map_one] at k
  have u : (read z j F.1,read z j F.2)=KSBlock.residual (z+p) b j :=
    parameter _ _ _ _ _
  rw [id_eq,←u]
  exact k

end
end KSLiftBezout