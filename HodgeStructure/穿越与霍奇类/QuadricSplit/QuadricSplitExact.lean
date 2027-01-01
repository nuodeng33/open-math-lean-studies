import QuadricSplitTest

noncomputable section

open TensorProduct

namespace QuadricSplit

variable {k A B C D V W Z : Type*} [Field k]
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup D] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
  [Module k A] [Module k B] [Module k C] [Module k D]
  [Module k V] [Module k W] [Module k Z]

variable (S : Segment V A k)

theorem boundary_lift (inv : ∀ v, S.sign (S.sign v) = v)
    (keep : ∀ v ∈ S.upper, S.sign v ∈ S.upper)
    {x : V} (he : S.sign x=x) {t : A} (ht : t ∈ S.auxLow)
    (hu : S.δ t ∈ S.auxHigh) (h : ∃ a ∈ S.lower, x-S.d a ∈ S.upper) :
    ∃ u ∈ S.terms, total S u = cycle S x t := by
  obtain ⟨a,ha,hy⟩ := h
  refine ⟨S.sign (x-S.d a) ⊗ₜ[k] t + a ⊗ₜ[k] S.δ t,
    S.terms.add_mem (S.two _ (keep _ hy) _ ht) (S.one _ ha _ hu),?_⟩
  rw [map_add,total_tmul,total_tmul,inv,S.zero,tmul_zero,add_zero,
    map_sub S.sign,he,S.anti,map_sub S.d,map_neg,S.square,neg_zero,sub_zero,
    sub_tmul,cycle]
  abel

theorem exact_test (inv : ∀ v, S.sign (S.sign v) = v)
    (keep : ∀ v ∈ S.upper, S.sign v ∈ S.upper) {x : V}
    (hx : x ∈ S.lower) (hz : S.d x ∈ S.upper) (he : S.sign x = x)
    {t : A} (ht : t ∈ S.auxLow) (hu : S.δ t ∈ S.auxHigh)
    {l : A →ₗ[k] k} (hl : Test S l) (h₀ : l t=0) (h₁ : l (S.δ t)=1) :
    cycle S x t ∈ S.terms ∧ total S (cycle S x t)=0 ∧
      ((∃ u ∈ S.terms, total S u = cycle S x t) ↔
         ∃ a ∈ S.lower, x-S.d a ∈ S.upper) :=
  ⟨cycle_terms S hx hz ht hu, cycle_closed S he _,
    detect_cycle S hl h₀ h₁ x, boundary_lift S inv keep he ht hu⟩

end QuadricSplit
