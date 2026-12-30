import GlyphFill

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]

omit [Fintype I] in
theorem oppositeParts (x : ℤ) :
    0 ≤ max x 0 ∧ 0 ≤ max (-x) 0 ∧ max x 0 - max (-x) 0 = x ∧
    max x 0 + max (-x) 0 = |x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
    omega
  · rw [abs_of_nonpos h]
    omega

theorem profileExists {m k t : I → ℤ} {q : ℤ} (hm : ∀ i, 1 ≤ m i)
    (hk : ∀ i, slots m i * |t i| ≤ k i)
    (hl : cost (slots m) t ≤ q) (hu : q ≤ 2*(∑ i, k i) - cost (slots m) t) :
    ∃ u : Profile I, Fits m k t q u := by
  let y (i : I) := slots m i * |t i|
  have he : cost (slots m) t = ∑ i, y i := rfl
  let a (i : I) := max (slots m i * t i) 0
  let b (i : I) := max (-(slots m i * t i)) 0
  have h (i : I) : 0 ≤ a i ∧ 0 ≤ b i ∧ a i-b i = slots m i*t i ∧ a i+b i = y i := by
    have ha := oppositeParts (slots m i*t i)
    rwa [abs_mul, abs_of_pos (slots_pos hm i)] at ha
  have hh : q - cost (slots m) t ≤ 2 * ∑ i, (k i-y i) := by
    rw [sum_sub_distrib,←he]
    linarith
  obtain ⟨u,d,p,hp,hq⟩ := fillOld (fun i => k i - y i)
    (fun i => sub_nonneg.mpr (hk i)) _ (sub_nonneg.mpr hl) hh
  refine ⟨⟨a,b,u,d,p⟩,?_,?_⟩
  · intro i
    obtain ⟨ha,hb,hc,hd⟩ := h i
    obtain ⟨hu,he,hg,hw⟩ := hp i
    refine ⟨ha,hb,hu,he,hg,hc,?_⟩
    dsimp
    linarith
  · have hs : (∑ i, (a i+b i+d i+2*p i)) = (∑ i, y i) + ∑ i, (d i+2*p i) := by
      rw [←sum_add_distrib]
      exact sum_congr rfl (fun i _ => by linarith [(h i).2.2.2])
    dsimp
    rw [hs,←he,hq]
    ring

theorem profileIff {m : I → ℤ} (hm : ∀ i, 1 ≤ m i)
    (k t : I → ℤ) (q : ℤ) :
    (∃ u : Profile I, Fits m k t q u) ↔
    (∀ i, slots m i * |t i| ≤ k i) ∧
      cost (slots m) t ≤ q ∧ q ≤ 2*(∑ i, k i) - cost (slots m) t := by
  exact ⟨fun ⟨_,h⟩ => costBounds hm h,fun ⟨a,b,c⟩ => profileExists hm a b c⟩

end
end FiniteHodge
