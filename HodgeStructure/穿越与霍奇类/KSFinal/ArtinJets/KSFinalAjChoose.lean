import KSFinalAjJoint

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

variable {W : Type} [AddCommGroup W] [Module K W]

theorem sub_dim [FiniteDimensional K V] {j : ℕ} (hj : j≤finrank K V) :
    ∃ U : Submodule K V,finrank K U=j := by
  have he : finrank K (Fin j→K)≤finrank K V := by simpa using hj
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp he
  exact ⟨f.range,by rw [LinearMap.finrank_range_of_inj hf,finrank_fintype_fun_eq_card,
    Fintype.card_fin]⟩

theorem choose_inside [FiniteDimensional K B] {j : ℕ} {U : Submodule K B}
    (hj : j≤finrank K U) : ∃ S : Submodule K B,S≤U ∧ finrank K S=j := by
  obtain ⟨T,hT⟩ := sub_dim hj
  exact ⟨T.map U.subtype,fun _ ⟨x,_,hx⟩ => hx ▸ x.property,by
    rw [Submodule.finrank_map_subtype_eq,hT]⟩

theorem quotient_map [FiniteDimensional K B] [FiniteDimensional K W]
    (hh : finrank K W ≤ finrank K B) : ∃ p : B→ₗ[K] W, Function.Surjective p := by
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp hh
  obtain ⟨p,hp⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨p,fun x => ⟨f x,LinearMap.congr_fun hp x⟩⟩

theorem pairing_kernel [FiniteDimensional K B] (S : Submodule K B) (L : Submodule K B)
    (h : S≤L) {j : ℕ} (hj : finrank K L+j=finrank K B) :
    lost K L S.dualAnnihilator=finrank K S+j := by
  have hh := mutual_rank L S.dualAnnihilator
  have hx : (L ⊓ S.dualAnnihilator.dualCoannihilator : Submodule K B)=S := by
    rw [Subspace.dualAnnihilator_dualCoannihilator_eq,inf_eq_right.mpr h]
  rw [hx] at hh
  rw [lost]
  omega

end ArtinJets
end
end KSFinal
