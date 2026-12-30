import KSFinalAjAdjust

namespace KSFinal
noncomputable section
namespace ArtinJets
open Module Sections

open scoped Classical
variable {K V B : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup B] [Module K B]

def rank1 (f : Row K V B) := finrank K f.first.range

def bound (r j : ℕ) := j + tri (r-j)

def total (r j : ℕ) := tri r + bound r j

def lost (K : Type) [Field K] {B : Type} [AddCommGroup B] [Module K B]
    (l : Submodule K B) (r : Submodule K (Dual K B)) :=
  finrank K B - finrank K (pairImage l r)

def firstLoss (f : Row K V B) (g : Row K V (Dual K B)) := lost K (stage1 f) (stage1 g)
def nextLoss (f : Row K V B) (g : Row K V (Dual K B)) := lost K (stage2 f) (stage2 g)

theorem upper_dim [FiniteDimensional K V] (f : Row K V B) : rank1 f≤finrank K V := f.first.range.finrank_le

theorem rank_none {f : Row K V B} (h : f.first=0) : rank1 f=0 := by
  rw [rank1,h,LinearMap.range_zero,finrank_bot]

variable [FiniteDimensional K V] [FiniteDimensional K B]

omit [FiniteDimensional K V] in
theorem line_dim (f : Row K V B) :
    finrank K B=finrank K (stage1 f)+rank1 f := by
  rw [add_comm]
  exact f.first.finrank_range_add_finrank_ker.symm

theorem clipped (f : Row K V B) :
    finrank K B ≤ finrank K (stage2 f)+bound (finrank K V) (rank1 f) := by
  let U := f.first.range
  let q := (shadow U).mkQ.comp f.second
  have hs := (q.domRestrict (stage1 f)).finrank_range_add_finrank_ker
  have hc := (q.domRestrict (stage1 f)).range.finrank_le
  rw [residue_rank] at hc
  have hm := Submodule.finrank_mono (show
      ((q.domRestrict (stage1 f)).ker.map (stage1 f).subtype) ≤ stage2 f by
    rintro _ ⟨x,hx,rfl⟩
    rw [stage_two]
    exact ⟨x.property,(Submodule.Quotient.mk_eq_zero _).mp hx⟩)
  rw [Submodule.finrank_map_subtype_eq] at hm
  change _≤tri (finrank K V-rank1 f) at hc
  rw [line_dim f,bound]
  omega

omit [FiniteDimensional K V] in
theorem split_rank (l : Submodule K B) (r : Submodule K (Dual K B)) :
    IsGreatest {q | Fits l r q} (finrank K B-lost K l r) := by
  have hb : finrank K (pairImage l r)≤finrank K B :=
    (pairImage l r).finrank_le.trans (Submodule.finrank_quotient_le _)
  rw [lost,Nat.sub_sub_self hb]
  exact exact_count _ _

end ArtinJets
end
end KSFinal
