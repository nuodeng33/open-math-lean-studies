import KSFinalAjShadow

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

theorem descends (U : Submodule K V) :
    (shadow U).dualCoannihilator=LinearMap.range (restrictAlong U.mkQ) := by
  ext b
  rw [vanishes]
  constructor
  · intro h
    obtain ⟨s,hs⟩ := U.mkQ.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr U.mkQ_surjective)
    have he (x y : V) : b.val (s (U.mkQ x)) y=b.val x y := by
      have hz : s (U.mkQ x)-x∈U := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change U.mkQ (s (U.mkQ x)-x)=0
        rw [map_sub,show U.mkQ (s (U.mkQ x))=U.mkQ x from
          LinearMap.congr_fun hs (U.mkQ x),sub_self]
      have hh := h _ hz y
      rwa [map_sub,LinearMap.sub_apply,sub_eq_zero] at hh
    refine ⟨restrictAlong s b,?_⟩
    apply Subtype.ext
    ext x y
    rw [restrict_apply,restrict_apply,he,b.property,he,b.property]
  rintro ⟨c,rfl⟩ x hx y
  have hx0 : U.mkQ x=0 := (Submodule.Quotient.mk_eq_zero _).mpr hx
  rw [restrict_apply,hx0,map_zero,LinearMap.zero_apply]

/-- Quadratic terms not accounted for by a lifted linear correction
    form the symmetric square of the first-order quotient in dimension. -/
theorem residue_rank [FiniteDimensional K V] (U : Submodule K V) :
    finrank K (Quad K V ⧸ shadow U)=tri (finrank K V-finrank K U) := by
  have hs := (shadow U).finrank_quotient_add_finrank
  have hd := Subspace.finrank_add_finrank_dualCoannihilator_eq (shadow U)
  have hc : finrank K ((shadow U).dualCoannihilator)=
      tri (finrank K V-finrank K U) := by
    rw [descends,LinearMap.finrank_range_of_inj (restrict_inj U.mkQ_surjective),
      dim_forms,Submodule.finrank_quotient]
  have hz : finrank K (Quad K V)=finrank K (forms K V) := Subspace.dual_finrank_eq
  rw [← hc]
  apply Nat.add_right_cancel (m:=finrank K (shadow U))
  exact hs.trans (hz.trans (hd.symm.trans (add_comm _ _)))

end ArtinJets
end
end KSFinal
