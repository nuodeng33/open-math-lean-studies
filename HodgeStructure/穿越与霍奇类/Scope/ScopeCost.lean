import ScopePair

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {J : Submodule ℝ (Matrix I I ℝ)}
variable {A B C : Matrix I I ℝ}
variable {x y z : I → ℝ}

def strict (J : Submodule ℝ (Matrix I I ℝ)) :=
  ∀ x : I → ℝ, x ⬝ᵥ x = 1 →
    ∃ B ∈ J, ∀ w : I → ℝ, w ⬝ᵥ w = 1 → loss x B w < 1/4

def costAtMost (J : Submodule ℝ (Matrix I I ℝ)) (e : ℝ) :=
  ∀ x : I → ℝ, x ⬝ᵥ x = 1 →
    ∃ B ∈ J, ∀ w : I → ℝ, w ⬝ᵥ w = 1 → loss x B w ≤ e^2

theorem lowTells (h : strict J) : tells J := by
  by_contra ht
  obtain ⟨x,y,hh⟩ := hiddenPair ht
  obtain ⟨B,hb,hB⟩ := h x hh.1
  rcases bad hh hb with hl|hl
  · exact (hB x hh.1).not_ge hl
  · exact (hB y hh.2.1).not_ge hl

theorem canExact (h : covers J) (x : I → ℝ) :
    ∃ B ∈ J, ∀ w, loss x B w = 0 := by
  have hs : (vecMulVec x x).transpose = vecMulVec x x := by
    ext i j
    simp [vecMulVec_apply,mul_comm]
  exact ⟨_,h _ hs,fun _ => by simp [loss]⟩

variable [DecidableEq I]
theorem midpoint (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    loss x ((1/2:ℝ) • 1) y = 1/4 := by
  unfold loss
  simp only [sub_mulVec,smul_mulVec,one_mulVec,rayEval,sub_dotProduct,
    dotProduct_sub,smul_dotProduct,dotProduct_smul,hx,hy,dotProduct_comm y x,smul_eq_mul]
  ring

theorem strictIff (hj : jordan J) (hs : selfAdj J) (h1 : 1 ∈ J) :
    strict J ↔ covers J := by
  refine ⟨fun h => (criterion hj hs h1).mpr (lowTells h),fun h x _ => ?_⟩
  obtain ⟨B,hb,hB⟩ := canExact h x
  exact ⟨B,hb,fun w _ => by rw [hB]; norm_num⟩

theorem threshold (hj : jordan J) (hs : selfAdj J) (h1 : 1 ∈ J)
    (e : ℝ) (he : 0 ≤ e) :
    costAtMost J e ↔ covers J ∨ 1/2 ≤ e := by
  constructor
  · intro h
    by_cases hh : 1/2 ≤ e
    · exact Or.inr hh
    left
    apply (strictIff hj hs h1).mp
    intro x hx
    obtain ⟨B,hb,hB⟩ := h x hx
    have hlt : e^2 < 1/4 := by nlinarith [lt_of_not_ge hh]
    exact ⟨B,hb,fun w hw => lt_of_le_of_lt (hB w hw) hlt⟩
  · rintro (h|h) x hx
    · obtain ⟨B,hb,hB⟩ := canExact h x
      exact ⟨B,hb,fun w _ => by rw [hB]; exact sq_nonneg _⟩
    refine ⟨_,J.smul_mem (1/2:ℝ) h1,fun w hw => ?_⟩
    rw [midpoint hx hw]
    nlinarith

end
end SignedBlocks
