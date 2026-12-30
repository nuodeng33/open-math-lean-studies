import LoomPair
namespace Sections
open Module Submodule
noncomputable section
variable {K V U : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U]
variable [FiniteDimensional K V] [FiniteDimensional K U]

theorem head_cost (P : Submodule K (V × U)) :
    finrank K (first P) + finrank K (lastOnly P) = finrank K P := by
  have h := map_rank (LinearMap.fst K V U) P
  have hw := map_rank (LinearMap.inr K V U) (lastOnly P)
  have hn : LinearMap.ker (LinearMap.inr K V U) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun _ hx => congrArg Prod.snd
      (show (LinearMap.inr K V U) _=0 from hx)
  rw [hn,inf_bot_eq,finrank_bot,add_zero] at hw
  rw [lost_first,hw] at h
  exact h

theorem tail_cost (P : Submodule K (V × U)) :
    finrank K (last P) + finrank K (firstOnly P) = finrank K P := by
  have h := map_rank (LinearMap.snd K V U) P
  have hw := map_rank (LinearMap.inl K V U) (firstOnly P)
  have hn : LinearMap.ker (LinearMap.inl K V U) = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun _ hx => congrArg Prod.fst
      (show (LinearMap.inl K V U) _=0 from hx)
  rw [hn,inf_bot_eq,finrank_bot,add_zero] at hw
  rw [lost_last,hw] at h
  exact h

theorem prod_cost (P : Submodule K V) (Q : Submodule K U) :
    finrank K (P.prod Q)= finrank K P+finrank K Q := by
  let e : P.prod Q ≃ₗ[K] P × Q := {
    toFun := fun x => (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
    invFun := fun z => ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq,finrank_prod]

end
end Sections
