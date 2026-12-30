import LedgerSingle
import WeaveEvery

namespace ParallelTrace
open Finset
noncomputable section

variable {C I : Type*} [Fintype C] [Fintype I]
open FiniteHodge
variable {B : Type*} [DecidableEq B] [DecidableEq I]

omit [Fintype C] in
theorem shortPrice (b : I → B) (f : I → C) {K H L : ℤ} (hk : 0 < K)
    (hg : 4*K < H) (hl : L ≤ K) (s : Set C) :
    one f (fees H (table b)) s L ↔
      CurveArises (fees H (table b)) (Within f s) (L * rate H (table b).length+1) := by
  have hr := (rates hk hg (table b).length).1
  constructor
  · rintro ⟨t,ht,hs,he,hn⟩
    have hb := (signedKernel b hk hg (show size t ≤ K from hs.trans hl)).mp he
    refine ⟨t,⟨hn,ht⟩,he,?_⟩
    rw [exactPrice H hb.2,mul_comm]
    exact Int.lt_add_one_iff.mpr (mul_le_mul_of_nonneg_right hs hr.le)
  · rintro ⟨t,⟨hn,ht⟩,he,hc⟩
    have hx := mul_le_mul_of_nonneg_right hl hr.le
    obtain ⟨_,_,hp⟩ := (exactShort b hk hg hx t).mp ⟨he,Int.lt_add_one_iff.mp hc⟩
    rw [mul_comm L] at hp
    exact ⟨t,ht,le_of_mul_le_mul_left hp hr,he,hn⟩

omit [Fintype C] in
theorem baseCalendar (b : I → B) (f : I → C) {K H : ℤ} (hk : 0 < K)
    (hg : 4*K < H) (s : Set C) (L : ℤ) (hl : L ≤ K) :
    one (tag f) (fees H (table (side b))) s L ↔
      ∃ i, (∀ j, b j = b i → f j ∈ s) ∧ 2 * copies b (b i) ≤ L := by
  have hr := (rates hk hg (table (side b)).length).1
  rw [shortPrice (side b) _ hk hg hl, (precise b f hk hg).2.2 s _
    (mul_le_mul_of_nonneg_right hl hr.le)]
  apply exists_congr
  intro i
  rw [mul_comm L]
  exact and_congr_right fun _ => mul_le_mul_iff_right₀ hr

end
end ParallelTrace
