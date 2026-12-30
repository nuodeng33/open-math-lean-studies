import KSFullActiveLabelSum

namespace KSHeld
open Filter Topology KSUniform KSSpecialize
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSRegular (FiniteAt)
open scoped Classical
variable {J : Type} {p : V} {ρ : V → V}

def flag (u : J) : Family J := ⟨_,constant (indicator {u})⟩

theorem germFlag (u : J) : germs J (flag u)=e {u} := rfl
theorem atFlag (u : J) (z : V) (j : J) : read z j (flag u)=indicator {u} j := rfl

theorem cut {M : Type} [AddCommGroup M] [Module ℂ M] (u i : J) (x : M) :
    indicator {u} i • x = if i=u then x else 0 := by
  simp only [indicator,Set.mem_singleton_iff]
  split
  · exact one_smul _ _
  exact zero_smul _ _

def combines (z : V) (b : Bool) (a r : Period → ℂ) (u : Period) : Prop :=
  ∀ j, (KSBlock.residual z b j).1 * a j + (KSBlock.residual z b j).2 * r j=1-indicator {u} j

theorem one (b : Bool) {u : Period} (h : u ∈ labels p b) :
    ∃ a r : Family Period, ∀ᶠ z in 𝓝 0, combines (z+p) b (a.val z) (r.val z) u := by
  obtain ⟨v,w,t⟩ := oneInverse (J:=Period) p b id
  change _=1-e (labels p b) at t
  rw [singleIf p b h] at t
  obtain ⟨a,rfl⟩ := lift v
  obtain ⟨r,rfl⟩ := lift w
  let F := parameters p b (J:=Period) id
  have t' : germs _ (F.1*a + F.2*r)=germs _ (1-flag u) := by
    rw [map_add,map_mul,map_mul,map_sub,map_one,germFlag]
    exact t
  refine ⟨a,r,?_⟩
  filter_upwards [(KSSpecialize.same _ _).mp t'] with z e' j
  have k := e' j
  rw [map_add,map_mul,map_mul,map_sub,map_one,atFlag] at k
  have f : (read z j F.1,read z j F.2)=KSBlock.residual (z+p) b j :=
    parameter _ _ _ _ _
  rw [←f]
  exact k

end
end KSHeld