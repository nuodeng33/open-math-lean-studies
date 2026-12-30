import KSFullStratumSlots

namespace KSStratum
open Filter Topology KSRegular KSPin KSLocale KSResolve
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

variable (q : Axes) (b : Bool)

theorem singleChart [FiniteDimensional ℂ M] :
    Chart (single q b M) (KSSlot.single M)
      (fun z => KSDeflate.onePlain b M (q.f z)) 1 := by
  refine ⟨fun _ _ h => KSLocus.zeroSingle h,fun z => singleTop b (q.f z),
    fun _ e _ => KSCrop.oneRow q b (.inl e),?_⟩
  intro p x e t g
  exact singleMove q p 1 b e (g.mono fun z a j => singleTop b (q.f z) j _ (a j)) t g

theorem pairChart :
    Chart (pair q) (KSSlot.paired ℂ) (fun z => KSDeflate.doublePlain (q.f z)) 2 := by
  refine ⟨fun _ _ h => KSLocus.zeroPair h,fun z => pairTop (q.f z),
    fun _ e _ => KSCrop.bothRows q (.inl e),?_⟩
  intro p x e t g
  exact pairMove q p 2 e (g.mono fun z a j => pairTop (q.f z) j _ (a j)) t g

theorem fullChart (M : Type) [AddCommGroup M] [Module ℂ M] :
    ExactRead (simple M) (KSSlot.base M) (fun _ => 0)
      (fun _ => LinearMap.id (R:=ℂ)) 0 := by
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ h _ => KSCrop.plain M h,?_⟩
  intro p x _ t
  exact ⟨_,allConst p (simple M) (0:KSSlot.base M (0-1)),t.mono (fun _ h => h.symm)⟩

end
end KSStratum