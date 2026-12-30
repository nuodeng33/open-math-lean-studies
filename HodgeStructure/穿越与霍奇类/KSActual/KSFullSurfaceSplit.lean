import KSFullSurfaceCartesian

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

open KSKoszul (bottom)
variable (q : Axes) (b : Bool)

def put (M : Type) [AddCommGroup M] [Module ℂ M] : M →ₗ[ℂ] Box M where
  toFun := bottom
  map_add' := by
    intro x y
    funext j
    fin_cases j <;> simp [bottom]
  map_smul' := by
    intro r x
    funext j
    fin_cases j <;> simp [bottom]

theorem oneLocal (M : Type) [AddCommGroup M] [Module ℂ M] :
    LocalSlot (KSStratum.single q b M) (KSSlot.single M) 1 := by
  refine ⟨?_,put M,KSLocus.topSingle,fun _ => rfl⟩
  intro p
  filter_upwards [(toOrigin q p).eventually (KSLocus.shrinking (q.f p) b id)] with z v
  rw [KSLocale.center,sub_add_cancel] at v
  exact v

theorem bothLocal : LocalSlot (KSStratum.pair q) (KSSlot.paired ℂ) 2 := by
  refine ⟨?_,(put (Box ℂ)).comp (put ℂ),?_,fun _ => rfl⟩
  · intro p
    filter_upwards [(toOrigin q p).eventually (KSLocus.shrinking (q.f p) false (Prod.fst (β:=Period))),
      (toOrigin q p).eventually (KSLocus.shrinking (q.f p) true (Prod.snd (α:=Period)))]
      with z u v
    rw [KSLocale.center,sub_add_cancel] at u v
    exact fun _ t => ⟨u t.1,v t.2⟩
  intro y
  apply KSSlot.access.mpr
  intro a b h
  change bottom (bottom y) a b = 0
  fin_cases a <;> fin_cases b <;> norm_num [KSSlot.position] at h <;> rfl

theorem allLocal (G : Transport M) :
    ModelAt (simple M) (KSSlot.base M) 0 G
      (fun _ => LinearMap.id (R:=ℂ)) Set.univ G := by
  refine ⟨fun z h => (h (Set.mem_univ z)).elim,fun _ _ _ => rfl,?_,?_⟩
  · exact fun _ x t => ⟨x,t.mono (fun _ v => v.2),Eventually.of_forall (fun _ _ => rfl)⟩
  exact fun _ r t => ⟨r,t.mono (fun _ v => ⟨fun m => (m rfl).elim,v⟩),
    Eventually.of_forall (fun _ _ => rfl)⟩

end
end KSSurface