import KSFinalAjRow

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

/-- A finite list represents the first-order change of a section:
    the list entries are pairs of a central vector and a linear coefficient. -/
def adjustment (f : Row K V B) (L : List (B × V)) : Quad K V :=
  (L.map fun p => times K (f.first p.1) p.2).sum

theorem adjustment_mem (f : Row K V B) (L : List (B × V)) :
    adjustment f L∈shadow f.first.range := by
  induction L with
  | nil => exact Submodule.zero_mem _
  | cons z L ih =>
    change times K (f.first z.1) z.2+adjustment f L∈_
    exact Submodule.add_mem _ (shadow_in f.first.range ⟨z.1,rfl⟩ z.2) ih

theorem adjust_scale (f : Row K V B) (L : List (B × V)) (a : K) :
    adjustment f (L.map fun p => (p.1,a • p.2))=a • adjustment f L := by
  induction L with
  | nil => simp [adjustment]
  | cons z L ih =>
    change times K (f.first z.1) (a • z.2)+adjustment f _ =
      a • (times K (f.first z.1) z.2+adjustment f L)
    rw [ih,smul_add]
    congr 1
    ext b
    exact map_smul (b.val _) a _

theorem realize_change (f : Row K V B) (q : Quad K V) (hq : q∈shadow f.first.range) :
    ∃ L,adjustment f L=q := by
  induction hq using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨_,⟨x,rfl⟩,y,rfl⟩ := hp
    exact ⟨[(x,y)],by simp [adjustment]⟩
  | zero => exact ⟨[],rfl⟩
  | add _ _ _ _ ih ij =>
    obtain ⟨L,rfl⟩ := ih
    obtain ⟨T,rfl⟩ := ij
    exact ⟨L++T,by simp [adjustment]⟩
  | smul a _ _ ih =>
    obtain ⟨L,rfl⟩ := ih
    exact ⟨_,adjust_scale _ _ _⟩

theorem lift_criterion (f : Row K V B) (x : B) :
    x∈stage2 f ↔ f.first x=0 ∧ ∃ L, f.second x+adjustment f L=0 := by
  rw [stage_two]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro hx
    obtain ⟨L,hL⟩ := realize_change f _ (Submodule.neg_mem _ hx)
    exact ⟨L,by rw [hL,add_neg_cancel]⟩
  rintro ⟨L,hL⟩
  rw [eq_neg_of_add_eq_zero_left hL]
  exact Submodule.neg_mem _ (adjustment_mem f L)

end ArtinJets
end
end KSFinal
