import KSFullSurfaceDirect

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

variable [AddCommGroup J] {d : Δ → J} {B : Transport (J → M)}

theorem fromOut (u : LocalSlot s A i) (m : moves s d) (h : slotCompat s F G)
    (b : ∀ a z x j, B a z x (j+d a)=F a z (x j)) :
    ModelAt (each J M) (KSLevel.product (fun _ => A)) i B
      (readOut s) (actual s) G := by
  refine ⟨fun z e x => by rw [(outside s z e).1];rfl,equivOut m h b,?_,?_⟩
  · intro p x t
    by_cases l : p ∈ actual s
    · obtain ⟨j,v⟩ := l
      refine ⟨fun z => s.evaluate (x z j),?_,(readUniqueOut u p v).mono fun z y e => y e (x z)⟩
      filter_upwards [t] with z c
      exact (c.2 j).linear s.evaluate
    exact ⟨fun _ => 0,Eventually.of_forall (fun _ => FiniteAt.constant _),
      (emptyClose u p l).mono fun _ t' w => (t' w).elim⟩
  intro p r t
  obtain ⟨a,g,c⟩ := u.split
  refine ⟨fun z _ => a (r z),?_,?_⟩
  · filter_upwards [t] with z d'
    exact ⟨fun _ => g _,fun _ => d'.linear a⟩
  apply Eventually.of_forall
  rintro z ⟨j,v⟩
  rw [outAt s z v,c]

end
end KSSurface