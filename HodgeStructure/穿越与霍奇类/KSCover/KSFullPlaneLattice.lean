import KSFullPlaneShifts

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSOuter
open KSDeck (Γ V I planeMap plane)

theorem injective : Function.Injective offset := by
  intro a b h
  apply (Function.LeftInverse.injective unpack)
  apply embedInjective
  have p := congrArg KSPatch.arrange h
  rwa [offset,offset,KSPatch.packageUnpack,KSPatch.packageUnpack] at p

theorem unique (a b : Δ) (z : V) (h : shift a z = shift b z) : a=b :=
  injective (add_left_cancel h)

theorem orbit (k : Fin 6) (a : Δ) (z : V) : planeMap k (shift a z) = planeMap k z := by
  apply KSDeck.inject k
  rw [KSDeck.descends,KSDeck.descends,translates]
  exact Atlas.projectLattice _ _

theorem torsor (k : Fin 6) (x y : V) :
    planeMap k x = planeMap k y ↔ ∃! a, shift a x = y := by
  constructor
  · intro e
    have p := congrArg (KSPatch.split k) e
    rw [KSDeck.descends,KSDeck.descends] at p
    obtain ⟨v,h⟩ := Atlas.equivalent (B:=Four) p.symm
    have a : shift (pack v) x = y := by
      apply (Function.LeftInverse.injective KSPatch.unpackPackage)
      rw [translates,release,h,add_sub_cancel]
    exact ⟨_,a,fun b s => unique _ _ _ (s.trans a.symm)⟩
  rintro ⟨a,rfl,_⟩
  exact (orbit _ _ _).symm

theorem towards (a : Δ) (x y : V) (h : plane x) (t : plane y)
    (e : shift a x = y) : a.1=0 := by
  have q := (KSDeck.torsor 4 x h y t).mp ((torsor 4 x y).mpr
    ⟨_,e,fun b u => unique _ _ _ (u.trans e.symm)⟩)
  obtain ⟨b,k,_⟩ := q
  exact congrArg Prod.fst (unique a (0,b) x
    (e.trans ((tangential b x).trans k).symm))

theorem one (k : Fin 6) (z : V) :
    planeMap k z ∈ KSDeck.surface k ↔ ∃! m, plane (reset m z) := by
  constructor
  · intro h
    rw [←KSDeck.cover] at h
    obtain ⟨w,p,e⟩ := h
    obtain ⟨a,rfl,_⟩ := (torsor k w _).mp e
    have g : shift a w = sector a.1 (KSDeck.shift a.2 w) := by
      have x : sector 0 w = w := shiftZero w
      simpa only [x,zero_add] using transport a 0 w
    rw [g]
    have u := KSDeck.shiftPlane a.2 w p
    refine ⟨a.1,by simpa only [resetSector] using u,?_⟩
    intro m v
    have r := towards ((a.1,0)+(-m,0)) _ _ u v (shiftPlus _ _ _)
    exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using r)).symm
  rintro ⟨m,h,_⟩
  have p := KSDeck.liftable k h
  rwa [reset,orbit] at p

end
end KSPlane