module

public import AResultantGeneric.ActualAxisOpen
public import AQuadric.Stationary
public import AQuadric.System

@[expose] public section
namespace MultiplicationBudget.Ch2AffineStationaryCount
open AQuadric AQuadricParam AResultant.Generic
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
/-- The exact affine stationary-point count, forgetting only the uniquely determined fourth multiplier. -/
theorem affine_stationary_count (d : Input K) (hop : specialize d actualFullOpen ≠ 0) :
    Nat.card {p : K × K × K // d.stationary p.1 p.2.1 p.2.2} = 22 := by
  classical
  have hG : d.General := (actual_principal_conditions d _ hop).1
  let f : {p : K × K × K // d.stationary p.1 p.2.1 p.2.2} → {x : Point K // d.system x} := fun p =>
    let h := ((d.stationary_iff hG.k hG.smooth).mp p.property).exists
    ⟨⟨p.val.1,p.val.2.1,p.val.2.2,h.choose⟩,(d.high_system _ hG.k).mp h.choose_spec⟩
  have hi : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg (fun p => p.val.u) he
    apply Prod.ext
    · exact congrArg (fun p => p.val.w) he
    · exact congrArg (fun p => p.val.l) he
  have hs : Function.Surjective f := by
    rintro ⟨⟨u,w,l,g⟩,hx⟩
    have hg : d.High ⟨u,w,l,g⟩ := (d.high_system _ hG.k).mpr hx
    obtain ⟨hc,hm⟩ := (d.high_iff _ hG.k).mp hg
    have hst : d.stationary u w l := ⟨hc,fun U W L ht => by
      simpa only [ht,mul_zero,add_zero] using (d.multiplier_iff g).mp hm U W L⟩
    let e := (d.stationary_iff hG.k hG.smooth).mp hst
    let h := e.exists
    have hchoose : h.choose = g := e.unique h.choose_spec hg
    refine ⟨⟨(u,w,l),hst⟩,?_⟩
    apply Subtype.ext
    change Point.mk u w l h.choose = Point.mk u w l g
    rw [hchoose]
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).trans (actualFullOpen_count d hop)
#print axioms affine_stationary_count
end
end MultiplicationBudget.Ch2AffineStationaryCount
