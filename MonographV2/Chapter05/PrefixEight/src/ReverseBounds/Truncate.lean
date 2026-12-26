module

public import ReverseBounds.Filled

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open MeasureTheory Set

variable {M n c b z d : ℕ} {D : Finset ℕ} {f : ℕ → ℝ → ℝ} {x : ℝ}

/-- Every pivot from 4 to M gets unit mass, irrespective of the amount
of cancellation at the gate that produced it. -/
theorem Ledger.histogram (h : Ledger b D n c) (M : ℕ) :
    ∃ f, Histogram 1 M D f ∧ power (total D f) ≤ (c:ℝ)+n ∧
      ∀ j ∈ D, 4 ≤ j → j ≤ M → ∃ x ∈ Icc (0:ℝ) 1, f j = strip (level j) x := by
  induction h with
  | start =>
    refine ⟨_,Histogram.blank M 1,?_,?_⟩
    · simp [power,total]
    intro i hi le
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    omega
  | @step D n c a z old fresh top _ ih =>
    obtain ⟨f,hf,hc,hx⟩ := ih
    push_cast
    by_cases ok : 4 ≤ z ∧ z ≤ M
    · obtain ⟨q,hq,hs,g,he⟩ := hf.add_tilt fresh top ok.1 ok.2
      refine ⟨q,hq,by linarith only [hs,hc],?_⟩
      intro j hj h₁ h₂
      rcases Finset.mem_insert.mp hj with rfl|mem
      · exact ⟨_,tilt_range top,g⟩
      rw [he _ mem]
      exact hx _ mem h₁ h₂
    let q := Function.update f z (0 : ℝ → ℝ)
    have hz := old.fresh fresh
    have hg : q z = 0 := Function.update_self ..
    have hi (j : ℕ) (hj : j ∈ D) : q j = f j := Function.update_of_ne
      (by intro e;exact fresh (e ▸ hj)) _ _
    have eq : total (insert z D) q = total D f := by
      funext t
      rw [total,Finset.sum_insert fresh,hg,Pi.zero_apply,zero_add]
      exact Finset.sum_congr rfl (fun j hj => by rw [hi j hj])
    refine ⟨q,⟨?_,?_,?_⟩,?_,?_⟩
    · rw [hi _ old.basic.1,hf.zero]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl|mem
      · exact Or.inl hg
      rw [hi j mem]
      exact hf.valid _ mem
    · rw [eq]
      exact hf.outside
    · rw [eq]
      linarith only [hc,Nat.cast_nonneg (α := ℝ) (cost D a z)]
    intro j hj h₁ h₂
    have mem := (Finset.mem_insert.mp hj).resolve_left (fun e => ok (e ▸ And.intro h₁ h₂))
    rw [hi _ mem]
    exact hx _ mem h₁ h₂

def covered (d M : ℕ) (p : ℝ → ℝ) := ∫ t, band (level d) (level M) t * p t

lemma coverage_half (hd : 0 < d) (hl : 2*d ≤ z) (hu : z ≤ M) (hx : x ∈ Icc (0:ℝ) 1) :
    1/2 ≤ covered d M (strip (level z) x) := by
  have hp := strip_density (level z) hx
  have h₁ : level d ≤ level z-1 := by
    have he := level_le (show 0 < 2*d by positivity) hl
    rw [level_mul (by decide) hd,level_two] at he
    linarith
  have h₂ := level_le (by omega) hu
  have he : (1/2:ℝ) = ∫ t, (1/2:ℝ)*band (level z-1) (level z) t := by
    rw [integral_const_mul,band_area (by linarith : level z-1 ≤ level z)]
    ring
  rw [he,covered]
  refine integral_mono ((band_integrable ..).const_mul _)
    ((strip_integrable ..).bdd_mul (c := 1) (band_integrable ..).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs,abs_of_nonneg (band_bounds ..).1];exact (band_bounds ..).2)) ?_
  intro t
  change 1/2 * band (level z-1) (level z) t ≤
    band (level d) (level M) t * strip (level z) x t
  by_cases h : t ∈ Ioc (level z-1) (level z)
  · rw [band_one h.1 h.2,band_one (h₁.trans_lt h.1) (h.2.trans h₂),mul_one,one_mul,
      strip,band_one (by linarith [h.1,hx.2] : level z+x-2 < t) h.2]
    linarith [(band_bounds (level z-x) (level z) t).1]
  rw [show band (level z-1) (level z) t = 0 from indicator_of_notMem h _,mul_zero]
  exact mul_nonneg (band_bounds ..).1 (hp.bounds _).1

lemma coverage_full (hd : 0 < d) (hl : 4*d ≤ z) (hu : z ≤ M) (hx : x ∈ Icc (0:ℝ) 1) :
    covered d M (strip (level z) x) = 1 := by
  have h₁ : level d ≤ level z+x-2 := by
    have he := level_le (show 0 < 4*d by positivity) hl
    rw [level_mul (by decide) hd,show 4 = 2*2 from rfl,
      level_mul (by decide) (by decide),level_two] at he
    linarith [hx.1]
  have he : (fun t => band (level d) (level M) t * strip (level z) x t) = strip (level z) x := by
    funext t
    rcases le_or_gt t (level d) with lo|lo
    · rw [strip_early hx.2 (lo.trans h₁),mul_zero]
    rcases le_or_gt t (level z) with hi|hi
    · rw [band_one lo (hi.trans (level_le (by omega) hu)),one_mul]
    rw [strip_late x hi,mul_zero]
  rw [covered,he]
  exact strip_mass _ hx

end
end MultiplicationBudget.ReverseBounds
