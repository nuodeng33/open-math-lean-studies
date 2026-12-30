import KSFinalYTrace

namespace KSFinal
noncomputable section
namespace Layer
open Criterion
open Forms

variable {N : Type} [Fintype N] [DecidableEq N]
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

variable (C : (Square ℚ N)ˣ) (hc : C.val.transpose = -C.val)
    (H : Subalgebra ℚ (Square ℚ N))

def horizontal (p : Four N) := ∀ z∈H, measure C hc p z∈H

theorem trace_cheap (a b : Mat N) (ha : a∈H) (hb : b∈H) :
    collapse a b ∈free C hc H := by
  have hT : (tr ℚ N).smulRight (1:Mat N) ∈free C hc H :=
    Algebra.subset_adjoin (show _∈primitive C hc H from Or.inr (Or.inl rfl))
  have ha' : LinearMap.mulLeft ℚ a ∈free C hc H :=
    Algebra.subset_adjoin (show _∈primitive C hc H from
      Or.inr (Or.inr ⟨a,ha,Or.inl rfl⟩))
  have hb' : LinearMap.mulLeft ℚ b ∈free C hc H :=
    Algebra.subset_adjoin (show _∈primitive C hc H from
      Or.inr (Or.inr ⟨b,hb,Or.inl rfl⟩))
  have he : collapse a b =
      LinearMap.mulLeft ℚ b*((tr ℚ N).smulRight 1*LinearMap.mulLeft ℚ a) := by
    apply LinearMap.ext
    intro X
    change (a*X).trace • b=b*((a*X).trace • (1:Mat N))
    rw [mul_smul_comm,mul_one]
  rw [he]
  exact (free C hc H).mul_mem hb' ((free C hc H).mul_mem hT ha')

theorem pattern_cheap {M : Op N} (hm : M∈pattern C hc H) : M∈free C hc H := by
  obtain ⟨a,ha,b,hb,h⟩ := hm
  rcases h with rfl|rfl|rfl
  · exact entry_allow _ _ _ _ _ ha hb
  · exact (free C hc H).mul_mem (entry_allow _ _ _ _ _ ha hb)
      (Algebra.subset_adjoin (show (adjoint C hc).ρ∈primitive C hc H from Or.inl rfl))
  · exact trace_cheap _ _ _ _ _ ha hb

theorem collapse_pre (M : Op N) (a b : Mat N) :
    M*collapse a b = collapse a (M b) := by
  apply LinearMap.ext
  intro x
  rw [mul_apply_eq_comp,collapsed,collapsed,map_smul]

theorem collapse_post (p : Four N) (hp : Alt p) (a b : Mat N) :
    collapse a b * measure C hc p = collapse (measure C hc p a) b := by
  apply LinearMap.ext
  intro x
  rw [mul_apply_eq_comp,collapsed,collapsed,symmetric_test C hc p hp,Matrix.trace_mul_comm]

theorem pre_pattern (hρ : invariant C hc H) (p : Four N) (hp : Alt p)
    (hh : horizontal C hc H p) (M : Op N) (hm : M∈pattern C hc H) :
    measure C hc p*M ∈ free C hc H ∨
      ∃ a∈H, ∃ b∈H, measure C hc p*M=measure C hc p*sandwich a b := by
  obtain ⟨a,ha,b,hb,h⟩ := hm
  rcases h with rfl|rfl|rfl
  · exact Or.inr ⟨a,ha,b,hb,rfl⟩
  · refine Or.inr ⟨_,hρ b hb,_,hρ a ha,?_⟩
    rw [sand_flip C hc,← mul_assoc,pre_fixed C hc p hp]
  · rw [collapse_pre]
    exact Or.inl (trace_cheap _ _ _ _ _ ha (hh b hb))

theorem post_pattern (p : Four N) (hp : Alt p)
    (hh : horizontal C hc H p) (M : Op N) (hm : M∈pattern C hc H) :
    M*measure C hc p ∈ free C hc H ∨
      ∃ a∈H, ∃ b∈H, M*measure C hc p=sandwich a b*measure C hc p := by
  obtain ⟨a,ha,b,hb,h⟩ := hm
  rcases h with rfl|rfl|rfl
  · exact Or.inr ⟨a,ha,b,hb,rfl⟩
  · refine Or.inr ⟨a,ha,b,hb,?_⟩
    rw [mul_assoc,post_fixed C hc p hp]
  · rw [collapse_post C hc p hp]
    exact Or.inl (trace_cheap _ _ _ _ _ (hh a ha) hb)

end Layer
end
end KSFinal
