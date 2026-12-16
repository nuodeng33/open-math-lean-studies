import MAISO4Chart
/-! # Uniform bounds on every rescaled optimizer -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

variable {q K r : ℝ} {p : Chart}
theorem Sample.norms (h : Admissible q K) (s : Sample q r p) :
    strain q p ≤ budget q*1000/q ∧ gapSum p ≤ budget q*10/q^2 := by
  have hu := h.hq
  have he := s.money
  unfold fees at he
  have ht : 0 ≤ strain q p := by unfold strain mass; positivity
  have hj : 0 ≤ gapSum p := by unfold gapSum; positivity
  constructor
  · apply (le_div_iff₀ h.hq).mpr
    linarith only [he,mul_nonneg (sq_nonneg q) hj]
  · apply (le_div_iff₀ (sq_pos_of_pos h.hq)).mpr
    linarith only [he,mul_nonneg h.hq.le ht]

def boxR (q : ℝ) := budget q*1000/q+budget q*10/q^2+1

set_option maxHeartbeats 600000 in
theorem Sample.bounded (h : Admissible q K) (s : Sample q r p) (i : Fin 9) :
    |p i| ≤ 10*boxR q := by
  have hs : 0 ≤ strain q p := by unfold strain mass; positivity
  have ht : 0 ≤ gapSum p := by unfold gapSum; positivity
  obtain ⟨hx,hy⟩ := s.norms h
  have he : 1 ≤ boxR q := by unfold boxR;linarith only [hs,ht,hx,hy]
  have hu : strain q p + gapSum p ≤ boxR q := by unfold boxR;linarith only [hx,hy]
  have hr : radii p ≤ 4*boxR q := by
    unfold radii
    unfold strain mass at hu
    linarith only [hu,ht,sq_nonneg (p 3),sq_nonneg (p 4),sq_nonneg (p 7),
      sq_nonneg (off q (p 5+p 6) (p 8))]
  have ha := s.lo
  have hb := s.hi.trans ((mul_le_of_le_one_left (show 0 ≤ radii p by
    unfold radii; positivity) s.lt.le).trans hr)
  unfold aperture at ha hb
  unfold strain mass gapSum at hu
  have aux (x : ℝ) (hm : x^2 ≤ boxR q) : |x| ≤ boxR q := by
    rw [abs_le]
    constructor <;> nlinarith only [hm,he,sq_nonneg (x-1),sq_nonneg (x+1)]
  have hh : |p 0| ≤ boxR q ∧ |p 1| ≤ boxR q ∧ |p 3| ≤ boxR q ∧ |p 4| ≤ boxR q ∧
      |p 5| ≤ boxR q ∧ |p 6| ≤ boxR q ∧ |p 7| ≤ boxR q ∧
        |off q (p 5+p 6) (p 8)| ≤ boxR q := by
    refine ⟨aux _ ?_,aux _ ?_,aux _ ?_,aux _ ?_,aux _ ?_,aux _ ?_,aux _ ?_,aux _ ?_⟩ <;>
      linarith only [hu,sq_nonneg (p 0),sq_nonneg (p 1),sq_nonneg (p 3),sq_nonneg (p 4),
        sq_nonneg (p 5),sq_nonneg (p 6),sq_nonneg (p 7),sq_nonneg (off q (p 5+p 6) (p 8))]
  obtain ⟨h₀,h₁,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hh
  have h₂ : |p 2| ≤ 10*boxR q := by
    rw [abs_le]
    constructor <;> linarith only [ha,hb,abs_le.mp h₀,abs_le.mp h₁,he]
  have hh₈ : |p 8| ≤ 10*boxR q := by
    have hv : |(p 5+p 6)*(q/2)| ≤ 2*boxR q := by
      rw [abs_mul,abs_of_nonneg (by linarith [h.hq] : 0 ≤ q/2)]
      exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith [h.hu])).trans
        ((abs_add_le _ _).trans (by linarith only [h₅,h₆]))
    unfold off at h₈
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h₈,abs_le.mp hv,he]
  have hn : boxR q ≤ 10*boxR q := by linarith
  fin_cases i
  · exact h₀.trans hn
  · exact h₁.trans hn
  · exact h₂
  · exact h₃.trans hn
  · exact h₄.trans hn
  · exact h₅.trans hn
  · exact h₆.trans hn
  · exact h₇.trans hn
  · exact hh₈

#print axioms Sample.bounded

end
end MAIS.O4.Endpoint
