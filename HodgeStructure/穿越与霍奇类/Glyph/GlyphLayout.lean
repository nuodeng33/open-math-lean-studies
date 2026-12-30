import GlyphFeasible

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
def layout (m : I → ℤ) (s : Set I) (L : ℤ) : Prop :=
  ∃ (k : I → ℤ) (q : ℤ) (t : I → ℤ) (u : Profile I),
    (∀ i, 0 ≤ k i) ∧ (∀ i ∉ s, k i = 0) ∧ (∑ i, k i) < L ∧
    t ≠ 0 ∧ dot (gap m) t = 0 ∧ Fits m k t q u

theorem realizeLayout {m : I → ℤ} {s : Set I} {L : ℤ} (hm : ∀ i, 1 ≤ m i) :
    Arises m s L ↔ layout m s L := by
  constructor
  · rintro ⟨t,⟨hn,hz⟩,he,hc⟩
    let k (i : I) := slots m i * |t i|
    have hk : ∑ i, k i = cost (slots m) t := rfl
    obtain ⟨u,hu⟩ := (profileIff hm k t (cost (slots m) t)).mpr
      ⟨fun i => le_refl _,le_refl _,by rw [hk]; linarith⟩
    refine ⟨k,_,t,u,fun i => mul_nonneg (slots_pos hm i).le (abs_nonneg _),?_,hc,hn,he,hu⟩
    intro i hi
    simp only [k,hz i hi,abs_zero,mul_zero]
  · rintro ⟨k,q,t,u,_,hz,hl,hn,he,hu⟩
    obtain ⟨hk,_,_⟩ := costBounds hm hu
    refine ⟨t,⟨hn,?_⟩,he,lt_of_le_of_lt (sum_le_sum fun i _ => hk i) hl⟩
    intro i hi
    by_contra h
    have hl := mul_pos (slots_pos hm i) (abs_pos.mpr h)
    exact (not_lt.mpr ((hk i).trans (hz i hi).le)) hl

variable {J : Type*} [Fintype J]

theorem allIntervals {F : ℤ} (hf : 1 ≤ F) (v : I → J → ℚ) (hv : ∀ i, v i ≠ 0) :
    ∃ (m : I → ℤ) (C : ℤ), (∀ i, 1 ≤ m i) ∧ 0 < C ∧
      ∀ L, C ≤ L → L ≤ F*C → ∀ s : Set I,
        layout m s L ↔ ¬LinearIndependent ℚ (fun i : s => v i) := by
  obtain ⟨m,C,h⟩ := intervalForAll hf v hv
  refine ⟨m,C,h.1,h.2.1,?_⟩
  intro L hl hu s
  exact (realizeLayout h.1).symm.trans (h.2.2 L hl hu s)

end
end FiniteHodge
