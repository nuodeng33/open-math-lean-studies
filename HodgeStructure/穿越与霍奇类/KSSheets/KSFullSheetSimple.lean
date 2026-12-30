import KSFullSheetLabel

namespace KSSheet
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ Lift shift shiftZero shiftPlus sector reset)
open KSDeck (Γ V Sec)
open KSSeed (Period displacement)
open KSSingle (coords project mark)

theorem unique (b : Bool) (z : V) (m n : Period)
    (h : KSReframe.normal b (clear b m z)) (q : KSReframe.normal b (clear b n z)) :
    m=n :=
  KSSeed.displacementInjective (((atSupport b m z).mp h).symm.trans ((atSupport b n z).mp q))

theorem singles (k : Fin 6) (b : Bool) (z : V) :
    KSReframe.simple k b (KSDeck.planeMap k z) ↔
      ∃! m, KSReframe.normal b (clear b m z) := by
  constructor
  · intro h
    change KSDeck.planeMap k z ∈ {y | KSReframe.simple k b y} at h
    rw [←KSReframe.singles] at h
    obtain ⟨x,t,r⟩ := h
    obtain ⟨a,e,_⟩ := (KSPlane.torsor k x z).mp r
    have q : KSReframe.normal b (clear b (mark b a) z) := by
      apply (atSupport _ _ _).mpr
      rw [←e,KSCob.shiftValue,(KSCob.normal _ _).mp t,zero_add]
    exact ⟨mark b a,q,fun n f => unique b z _ _ f q⟩
  rintro ⟨m,t,_⟩
  change KSDeck.planeMap k z ∈ {y | KSReframe.simple k b y}
  rw [←KSReframe.singles]
  refine ⟨clear b m z,t,?_⟩
  exact (KSPlane.torsor k _ _).mpr ⟨axis b m,resetClear _ _ _,
    fun a u => KSPlane.unique _ _ _ (u.trans (resetClear b m z).symm)⟩

theorem preserved (b : Bool) (m : Period) (a : Δ) (z : V) :
    KSReframe.normal b (clear b (m+mark b a) (shift a z)) ↔
      KSReframe.normal b (clear b m z) := by
  rw [clearAdd,KSUnary.locus,(KSSingle.preserves _ _ _).1,
    (KSSingle.preserves _ _ _).2,←KSUnary.locus]

theorem sectorClear (b : Bool) (a : Δ) (z : V) :
    clear b (mark b a) (shift a z) = shift (project b a) z := by
  have h := clearAdd b 0 a z
  rw [zero_add] at h
  rw [h,show clear b 0 z = z by rw [clear,map_zero,neg_zero,shiftZero]]

end
end KSSheet