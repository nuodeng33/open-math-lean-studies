import KSFullPairPointSurface

namespace KSPairPoint
open CategoryTheory Opposite KSOctet KSFlex
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSValuation (fibre)
open KSProductOpen (values drop word level presheaf)
open KSContractSlot (take takeDrop)
open KSProjection (Domain)
variable {k l : Fin 6} {p q : V} {M N : KSSite.Sheaves} {Ω Ψ : Opened}

theorem compare (b : Bool) (M : KSSite.Sheaves) {r : KSPatch.D}
    (h : r ∈ side b Ω) (t : r ∈ side b Ψ) (x : values M b Ω) (y : values M b Ψ)
    (u : TopCat.Presheaf.germ M.val.presheaf (side b Ω) r h x =
      TopCat.Presheaf.germ M.val.presheaf (side b Ψ) r t y) :
    ∃ L : Domain, r ∈ L ∧ ∀ J : Opened, J ≤ around b L →
      ∀ (e : J ≤ Ω) (f : J ≤ Ψ), drop M b e x=drop M b f y := by
  obtain ⟨L,m,i,j,w⟩ :=
    TopCat.Presheaf.germ_eq M.val.presheaf r h t x y u
  refine ⟨L,m,?_⟩
  intro J a e f
  let d := homOfLE ((upper b a).trans (contains b L))
  have v := congrArg (fun c => M.val.map d.op c) w
  change M.val.map d.op (M.val.map i.op x) = M.val.map d.op (M.val.map j.op y) at v
  rw [←PresheafOfModules.map_comp_apply,←PresheafOfModules.map_comp_apply] at v
  exact v

theorem intersection {x : fibre k p M} {y : fibre l q N}
    {h : pt k l p q ∈ Ω} {t : pt k l p q ∈ Ψ}
    {s : values M false Ω} {u : values N true Ω}
    {r : values M false Ψ} {v : values N true Ψ}
    (a : Sample x y h s u) (b : Sample x y t r v) :
    ∃ J : Opened, ∃ e : J ≤ Ω, ∃ f : J ≤ Ψ, pt k l p q ∈ J ∧
       drop M false e s=drop M false f r ∧ drop N true e u=drop N true f v := by
  obtain ⟨L,o,c⟩ := compare false M (first h) (first t) s r (a.1.trans b.1.symm)
  obtain ⟨P,m,d⟩ := compare true N (second h) (second t) u v (a.2.trans b.2.symm)
  let J := (Ω ⊓ Ψ) ⊓ (around false L ⊓ around true P)
  have e : J ≤ Ω := inf_le_left.trans inf_le_left
  have f : J ≤ Ψ := inf_le_left.trans inf_le_right
  exact ⟨J,e,f,⟨⟨h,t⟩,o,m⟩,c J (inf_le_right.trans inf_le_left) e f,
    d J (inf_le_right.trans inf_le_right) e f⟩

end
end KSPairPoint