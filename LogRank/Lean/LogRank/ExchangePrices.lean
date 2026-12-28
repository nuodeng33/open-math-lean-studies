module

public import LogRank.ExchangeLink

/-! A single normalized filter supplies both operator bounds. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square
variable {Z : Type} [Fintype Z] {d : ℕ} {H P : Op Z d} {v : Key Z d → ℝ} {s t : ℝ}

theorem direct_cost (h : Probe v s H) (g : Shrink (hankel v) t P) :
    Cost (link H P) (d+1) := by
  have hc : Cost (1-P) 1 := by
    intro x
    rw [sub_mulVec,one_mulVec,one_mul]
    exact g.drop x
  have hu : Cost (1 : Op Z d) 1 := by
    intro x
    rw [one_mulVec,one_mul]
  simpa only [link,mul_one] using
    (shared_cost h.short).comp (hc.kron hu zero_le_one) (by positivity)

theorem turned_cost (h : Probe v s H) (g : Shrink (hankel v) t P) :
    Cost (turn (link H P)) ((d+1)*(t*s^2)) := by
  obtain ⟨C,hC,hc⟩ := h.factor
  rw [link_turn hC.symm g.symmetric]
  have ht := g.pos
  have hleft : Cost ((1-P) * hankel v) t := by
    intro x
    rw [← mulVec_mulVec,sub_mulVec,one_mulVec]
    exact shrink_leftover g x
  exact ((hleft.comp (merge_cost Z d) ht.le).comp
    ((support_short Z d).kron hc zero_le_one) (by positivity)).weaken (le_of_eq (by ring))

def normalized (H P : Op Z d) (j : Key Z d) :=
  (Real.sqrt ((d:ℝ) + 1))⁻¹ • slices (link H P) j

theorem normalized_bound (h : Probe v s H) (g : Shrink (hankel v) t P)
    (hδ : 0 ≤ δ) (hc : t * s^2 ≤ δ^2) :
    Bounds (normalized H P) δ := by
  have ht := g.pos
  have hd : 0 < (d:ℝ)+1 := by positivity
  refine ⟨hδ,?_,?_⟩
  · intro x
    simp only [normalized,smul_mulVec,en_factor,← Finset.mul_sum,slices_left]
    rw [inv_pow,Real.sq_sqrt hd.le,inv_mul_le_iff₀ hd]
    exact ((direct_cost h g).transp hd.le) _
  intro y
  simp only [normalized,transpose_smul,smul_mulVec,en_factor,← Finset.mul_sum,slices_right]
  rw [inv_pow,Real.sq_sqrt hd.le,inv_mul_le_iff₀ hd]
  apply (((turned_cost h g).transp (by positivity)) y).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (en_nn _)) hd.le

end LogRank.Exchange
