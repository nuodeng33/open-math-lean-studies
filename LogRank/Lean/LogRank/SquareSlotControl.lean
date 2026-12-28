module

public import LogRank.SquareSlotPeak

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d k N : ℕ} {v f : Key Z d → ℝ}
    {X ε : ℝ}

def cap (d : ℕ) := (threshold d (d+1))⁻¹

theorem cap_ge (d : ℕ) : 1 ≤ cap d := by
  obtain ⟨h,h'⟩ := threshold_bounds d (d+1)
  rw [cap,← one_div]
  exact (one_le_div h).mpr (by linarith)

theorem stage_control (hv : central v) (hf : en f ≤ 1) (hz : f (empty Z d) = 0)
    (hk : DegreeLE f k) (hd : k+k ≤ d) (he : 0 < ε) (ht : Tiny f v ε)
    (hN : 1 ≤ wt N * ε) :
    ∃ X : ℝ, 0 ≤ X ∧ controlled v f N X ∧ X^2 ≤ cap d * ε := by
  obtain ⟨X,hX,hx,s,hs,j,hj,hp⟩ := select_peak v f N
  refine ⟨X,hX,hx,?_⟩
  rw [cap,le_inv_mul_iff₀ (threshold_bounds _ _).1]
  by_contra! h
  have hq : X ≠ 0 := by
    intro heq
    rw [heq,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
    exact he.not_ge h.le
  have hh := absorb (v := v) (f := f) (N := N) hX h.le
    (fun _ _ _ hA ha => step_estimate hv hf hz hk hd he ht hN hX hA hx ha)
    0 (Nat.zero_le _) s (Nat.zero_le _) hs j hj
  rw [hp] at hh
  have hl := le_of_mul_le_mul_left hh (wt_pos _)
  rw [threshold] at hl
  linarith [hX.lt_of_ne (Ne.symm hq)]

theorem one_en (Z : Type) [Fintype Z] (d : ℕ) : en (Jet.one Z d) = 1 := by
  simp [en,dotProduct,Jet.one]

theorem stage_first (hx : controlled v f N X) (hd : 1 ≤ d) (j : ℕ) (hj : j ≤ N) :
    en (stage v j *ᵥ f) ≤ wt j * X := by
  have h := hx 1 hd j hj
  rwa [read_first,(stage_shrink _ _).symmetric] at h

theorem hankel_singleton (f v : Key Z d → ℝ) (hz : f (empty Z d) = 0) :
    f ⬝ᵥ (hankel v *ᵥ Jet.one Z d) = f ⬝ᵥ v := by
  rw [hankel_dot,clean_of hz,concat_one,dotProduct_comm]

theorem hankel_norm (v : Key Z d → ℝ) : en (hankel v *ᵥ Jet.one Z d) ≤ en v := by
  have hh : hankel v *ᵥ Jet.one Z d = clean v := by
    funext a
    simp only [mulVec,dotProduct,Jet.one,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    by_cases ha : a = empty Z d
    · simp [ha,hankel_empty,clean_nil]
    simp [hankel,ha,mulVec,dotProduct,merge_right,ite_mul,clean,present]
  rw [hh]
  exact clean_bound v

end LogRank.Square
