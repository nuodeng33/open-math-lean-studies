import CarryCentral

namespace Sections
open LinearMap Module Submodule
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
theorem first_section (a : Submodule K V) (b : Submodule K (Dual K V)) :
    ∃ f : pairImage a b →ₗ[K] V, (∀ x, f x ∈ a) ∧
      ∀ x, b.dualCoannihilator.mkQ (f x) = x.val := by
  let r : a →ₗ[K] pairImage a b :=
    (b.dualCoannihilator.mkQ.comp a.subtype).codRestrict (pairImage a b)
      (fun x => ⟨x.val,x.property,rfl⟩)
  have ho : Function.Surjective r := by
    intro y
    obtain ⟨v,hv,he⟩ := y.property
    exact ⟨⟨v,hv⟩,Subtype.ext he⟩
  obtain ⟨s,hs⟩ := r.exists_rightInverse_of_surjective (range_eq_top.mpr ho)
  refine ⟨a.subtype.comp s,fun x => (s x).property,fun x => ?_⟩
  exact congrArg (fun v : pairImage a b => v.val) (LinearMap.congr_fun hs x)

omit [FiniteDimensional K V] in
theorem dual_full {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (b : Submodule K (Dual K V)) (f : W →ₗ[K] V)
    (hf : ∀ x, f x ∈ b.dualCoannihilator → x=0) :
    LinearMap.range (f.dualMap.comp b.subtype) = ⊤ := by
  let P := LinearMap.range (f.dualMap.comp b.subtype)
  have he : P.dualCoannihilator = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply hf x
    rw [Submodule.mem_dualCoannihilator]
    intro φ hφ
    exact (Submodule.mem_dualCoannihilator _).mp hx _ ⟨⟨φ,hφ⟩,rfl⟩
  have hq := Subspace.finrank_add_finrank_dualCoannihilator_eq P
  rw [he,finrank_bot,add_zero] at hq
  apply Submodule.eq_top_of_finrank_eq
  rw [Subspace.dual_finrank_eq]
  exact hq

end
end Sections
