import KSFullActiveLabelData

namespace KSActiveLabel
open Filter Topology KSRegular KSLocalMove KSPartial
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
open scoped Classical
variable {I M : Type} [AddCommGroup M] [Module ℂ M] {A : Weight M}
    {D : V → I → M →+ M} {p : V} {c : I}

theorem insertMap (A : Weight M) (c : I) :
    KSSections.Map (simple M) (each I M) A (KSLevel.product (fun _ => A))
      0 (fun _ => extend c) := by
  refine ⟨⟨fun _ => scale c,?_⟩,fun _ => ⟨scale c,?_⟩⟩
  · intro z f h i
    by_cases t : i=c
    · simpa only [atExtend,ite_eq_left t] using! h
    simp only [atExtend,ite_eq_right t]
    exact FiniteAt.constant _
  intro n x h i
  rw [add_zero,atExtend]
  split
  · exact h
  exact Submodule.zero_mem _

def product (F : Family p A D c) :
    Retract p (each I M) (KSLevel.product (fun _ => A)) (fun z => KSLane.product (D z))
      (simple M) A (fun z => D z c) where
  π := atProduct c
  ι := extend c
  H := fun z => KSLane.product (factors F z)
  forward := ⟨⟨fun _ _ _ => rfl,fun e => e c⟩,fun _ => KSLevel.project _ c⟩
  backward := insertMap A c
  split x := by
    change extend c x c=x
    rw [atExtend,ite_eq_left rfl]
  pro _ _ := rfl
  sec z x := by
    funext i
    change D z i (extend c x i)=extend c (D z c x) i
    rw [atExtend,atExtend]
    split
    · subst i
      rfl
    exact map_zero _
  homotopy := by
    refine ⟨fun z r x => funext fun i => map_smul (F.L z i) r (x i),?_⟩
    intro n f q
    filter_upwards [q,regular F] with z h t
    exact ⟨fun i => F.grade z i n _ (h.1 i),fun i => t i _ (h.2 i)⟩
  cone := by
    filter_upwards [F.identity] with z h x
    funext i
    rw [Pi.sub_apply,atExtend]
    by_cases a : i=c
    · subst i
      exact h c (x c)
    rw [ite_eq_right a]
    simpa only [ite_eq_right a] using! h i (x i)

end
end KSActiveLabel