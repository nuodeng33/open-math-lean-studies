import KSFinalAjLeading

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

theorem no_first {f : Row K V B} (hf : f.first=0) :
    stage1 f=⊤ ∧ stage2 f=f.second.ker := by
  refine ⟨by rw [stage1,hf,LinearMap.ker_zero],?_⟩
  ext x
  rw [stage_two,hf,LinearMap.range_zero,shadow_bot,LinearMap.zero_apply,eq_self_iff_true,true_and]
  exact Iff.rfl

variable [FiniteDimensional K V] [FiniteDimensional K B]

theorem trailing_row (S : Submodule K B) (hS : finrank K S=tri (finrank K V)) :
    ∃ g : Row K V (Dual K B),g.first=0 ∧ stage2 g=S.dualAnnihilator := by
  have hn := S.dualAnnihilator.finrank_quotient_add_finrank
  have hs := Subspace.finrank_add_finrank_dualAnnihilator_eq S
  have hq : finrank K (Dual K B ⧸ S.dualAnnihilator)=finrank K (Quad K V) := by
    rw [dim_quad,← hS]
    apply Nat.add_right_cancel (m:=finrank K S.dualAnnihilator)
    exact hn.trans (Subspace.dual_finrank_eq.trans hs.symm)
  let e := LinearEquiv.ofFinrankEq _ _ hq
  let g : Row K V (Dual K B) := ⟨0,e.toLinearMap.comp S.dualAnnihilator.mkQ⟩
  refine ⟨g,rfl,?_⟩
  rw [(no_first (f:=g) rfl).2]
  ext x
  rw [LinearMap.mem_ker]
  change e (S.dualAnnihilator.mkQ x)=0 ↔ _
  rw [map_eq_zero_iff e e.injective]
  exact Submodule.Quotient.mk_eq_zero _

omit [FiniteDimensional K V] in
theorem only_line (f : Row K V B) {g : Row K V (Dual K B)} (hg : g.first=0) :
    firstLoss f g=rank1 f := by
  have hz := pairing_kernel (⊥ : Submodule K B) (stage1 f) bot_le (line_dim f).symm
  rw [firstLoss,(no_first hg).1]
  simpa only [Submodule.dualAnnihilator_bot,finrank_bot,zero_add] using hz

end ArtinJets
end
end KSFinal
