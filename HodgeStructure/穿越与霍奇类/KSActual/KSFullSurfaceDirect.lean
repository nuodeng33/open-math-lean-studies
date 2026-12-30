import KSFullSurfaceMultipliers

namespace KSSurface
open Filter Topology KSRegular KSPin KSLocale KSStratum KSNative
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSLevel (Weight)
open KSSeed (Period)
open KSKoszul (Box Both)
open KSUniform (labels both)
open scoped Classical
variable {J M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {p : V} {i : ℤ} {A : Weight M} {D : V → J → M →+ M}
open KSPlane (Δ shift)
open KSTranslate (Transport)
variable {s : Slice J M W} {F : Transport M} {G : Transport W}

variable [AddCommGroup J] {d : Δ → J} {B : Transport (J →₀ M)}

theorem fromIn (u : LocalSlot s A i) (m : moves s d) (h : slotCompat s F G)
    (b : ∀ a z x j, B a z x (j+d a)=F a z (x j)) :
    ModelAt (simple (J →₀ M)) (KSLevel.total (fun _ => A)) i B
      (readIn s) (actual s) G := by
  refine ⟨fun z e x => by rw [(outside s z e).2];rfl,equivIn m h b,?_,?_⟩
  · intro p x t
    by_cases l : p ∈ actual s
    · obtain ⟨j,v⟩ := l
      refine ⟨fun z => s.evaluate (x z j),?_,(readUniqueIn u p v).mono fun z y e => y e (x z)⟩
      filter_upwards [t] with z c
      exact ((components.mp c.2).2 j).linear s.evaluate
    exact ⟨fun _ => 0,Eventually.of_forall (fun _ => FiniteAt.constant _),
      (emptyClose u p l).mono fun _ t' w => (t' w).elim⟩
  intro p r t
  obtain ⟨a,g,c⟩ := u.split
  by_cases l : p ∈ actual s
  · obtain ⟨j,v⟩ := l
    refine ⟨fun z => Finsupp.single j (a (r z)),?_,?_⟩
    · filter_upwards [t] with z d'
      exact ⟨KSLevel.single _ j i (g _),(d'.linear a).linear (Finsupp.lsingle j)⟩
    filter_upwards [readUniqueIn u p v] with z e w
    rw [e w,Finsupp.single_eq_same,c]
  exact ⟨_,allConst p _ (0:KSLevel.total (fun _ : J => A) i),
    (emptyClose u p l).mono fun _ t' w => (t' w).elim⟩

end
end KSSurface