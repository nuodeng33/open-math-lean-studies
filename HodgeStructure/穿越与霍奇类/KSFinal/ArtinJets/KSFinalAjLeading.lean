import KSFinalAjChoose

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

abbrev Tail (U : Submodule K V) := Quad K V ⧸ shadow U

theorem choose_row (U : Submodule K V) (p : B→ₗ[K] U × Tail U)
    (hp : Function.Surjective p) :
    ∃ f : Row K V B, f.first.range=U ∧ stage2 f=p.ker := by
  obtain ⟨s,hs⟩ := (shadow U).mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (shadow U).mkQ_surjective)
  let f : Row K V B :=
    ⟨U.subtype.comp ((LinearMap.fst K U (Tail U)).comp p),
      s.comp ((LinearMap.snd K U (Tail U)).comp p)⟩
  have he : f.first.range=U := by
    ext v
    constructor
    · rintro ⟨y,rfl⟩
      exact (p y).1.property
    intro hv
    obtain ⟨x,hx⟩ := hp (⟨v,hv⟩,0)
    refine ⟨x,?_⟩
    change (p x).1.val=v
    rw [hx]
  refine ⟨f,he,?_⟩
  ext x
  rw [stage_two,he,LinearMap.mem_ker,← Submodule.Quotient.mk_eq_zero]
  have hx : (shadow U).mkQ (s (p x).2)=(p x).2 := LinearMap.congr_fun hs _
  change (p x).1.val=0 ∧ (shadow U).mkQ (s (p x).2)=0 ↔ p x=0
  rw [hx]
  constructor
  · exact fun ⟨h,g⟩ => Prod.ext (Subtype.ext h) g
  intro hz
  rw [hz]
  exact ⟨rfl,rfl⟩

variable [FiniteDimensional K V] [FiniteDimensional K B]

theorem leading_row {j : ℕ} (hj : j≤finrank K V)
    (hh : bound (finrank K V) j≤finrank K B) :
    ∃ f : Row K V B, rank1 f=j ∧
      finrank K (stage2 f)+bound (finrank K V) j=finrank K B := by
  obtain ⟨U,hU⟩ := sub_dim hj
  have hn : finrank K (U × Tail U)=bound (finrank K V) j := by
    rw [Module.finrank_prod]
    unfold Tail
    rw [residue_rank,hU]
    rfl
  obtain ⟨p,hp⟩ := quotient_map (hn.le.trans hh)
  obtain ⟨f,hf,hg⟩ := choose_row U p hp
  refine ⟨f,by rw [rank1,hf,hU],?_⟩
  rw [hg,← hn,add_comm]
  exact onto_rank hp

end ArtinJets
end
end KSFinal
