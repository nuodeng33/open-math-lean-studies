import WindowStability
import WindowWord
import LogRank.LiftSchedule

open LogRank LogRank.Jet LogRank.Square LogRank.NilTest LogRank.Compression Matrix
open scoped Classical
noncomputable section
namespace OrderWindow
namespace Word
variable {Z X : Type} {d k n : ℕ}

theorem local_stability {z : X → Z → ℝ} {x : X} {u : Key Z d → ℝ}
    (hu : u ∈ space z x) (w a : List Z) (s : Finset ℝ) (h0 : 0 ∉ s)
    (hs : ∀ i, freq z x a i ≠ 0 → freq z x a i ∈ s)
    (hn : 0 < n) (he : w.length + n*a.length ≤ d)
    (hlen : ∀ j < s.card, w.length + (n+1+j)*a.length ≤ d)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ j < s.card, |ray u w a (n+1+j)| ≤ B) :
    |ray u w a n| ≤ (price s - 1)*B := by
  obtain ⟨c,hc⟩ := finite_modes hu w a s hs
  rw [hc _ hn he, ← Real.norm_eq_abs]
  apply quantitative s h0 c _ hB
  intro j hj
  rw [mass, ← hc _ (by omega) (hlen j hj), Real.norm_eq_abs]
  exact hw j hj

variable [Fintype Z] {v : Key Z d → ℝ} {η : ℝ}

theorem coordinate {u : Key Z d → ℝ} (hu : en u ≤ η^2) (hη : 0 ≤ η)
    (i : Key Z d) : |u i| ≤ η := by
  have h : (u i)^2 ≤ en u := by
    rw [en,dotProduct,pow_two]
    exact Finset.single_le_sum (f := fun j => u j*u j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  exact (sq_le_sq₀ (abs_nonneg _) hη).mp (by rw [sq_abs]; exact h.trans hu)

/-- A noisy conclusion for the actual truncated Hankel error.
    Directions in a whole column can be tested by an arbitrary unit vector c. -/
theorem residual (z : X → Z → ℝ) (x : X)
    (hR : Cost (hankel v - Jet.F z x * hankel v) (η^2)) (hη : 0 ≤ η)
    (c : Key Z d → ℝ) (hc : en c ≤ 1)
    (w a : List Z) (s : Finset ℝ) (h0 : 0 ∉ s)
    (hs : ∀ i, freq z x a i ≠ 0 → freq z x a i ∈ s)
    (hn : 0 < n) (he : w.length + n*a.length ≤ d)
    (hlen : ∀ j < s.card, w.length + (n+1+j)*a.length ≤ d)
    {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ j < s.card, |ray (hankel v *ᵥ c) w a (n+1+j)| ≤ B) :
    |ray (hankel v *ᵥ c) w a n| ≤ η + (price s - 1)*(B+η) := by
  let u := hankel v *ᵥ c
  let m := Jet.F z x *ᵥ u
  have hk : en (u-m) ≤ η^2 := by
    have hr := (hR c).trans (mul_le_of_le_one_right (sq_nonneg η) hc)
    rw [Matrix.sub_mulVec,← Matrix.mulVec_mulVec] at hr
    exact hr
  have hb (t : ℕ) (ht : w.length+t*a.length ≤ d) :
      |ray u w a t - ray m w a t| ≤ η := by
    rw [ray,ray,dite_eq_left ht,dite_eq_left ht]
    exact coordinate hk hη _
  have hl (j : ℕ) (hj : j < s.card) : |ray m w a (n+1+j)| ≤ B+η := by
    have hw' : |ray u w a (n+1+j)| ≤ B := hw j hj
    have hf := hb _ (hlen j hj)
    have ht := (abs_sub _ _).trans (add_le_add hw' hf)
    rw [sub_sub_cancel] at ht
    exact ht
  have hm := local_stability (F_mem z x u) w a s h0 hs hn he hlen (add_nonneg hB hη) hl
  have hh := (abs_add_le _ _).trans (add_le_add (hb n he) hm)
  rw [sub_add_cancel] at hh
  exact hh

end Word

end OrderWindow
end
