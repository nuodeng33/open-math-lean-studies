module

public import LogRank.GaussianChart

/-! A multiplicative averaging step and a uniform bound on the
coupling scale for two adjacent points of a finite grid. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {n i : ℕ} {u e B₀ : ℝ}

theorem some_step (he : 0 ≤ e) (g : ℕ → ℝ)
    (hg : 1 ≤ g n) (h : g 0 < (1+e)^n) :
    ∃ i < n, g i ≤ (1+e) * g (i+1) := by
  by_contra! hnone
  have hg' (i : ℕ) (hi : i ≤ n) : (1+e)^i * g i ≤ g 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hnone i hi).le (by positivity)).trans
        (ih (Nat.le_of_succ_le hi))
  exact h.not_ge ((le_mul_of_one_le_right (by positivity) hg).trans (hg' n le_rfl))

def mesh (u : ℝ) (n i : ℕ) := u + i * (u/n)

theorem mesh_floor (hu : 0 < u) (i n : ℕ) : u ≤ mesh u n i :=
  le_add_of_nonneg_right (by positivity)

theorem mesh_inc (hu : 0 < u) (hn : 0 < n) (i : ℕ) :
    mesh u n i < mesh u n (i+1) := by
  have h : 0 < u/n := by positivity
  unfold mesh
  push_cast
  linarith

theorem mesh_cap (hu : 0 < u) (hi : i ≤ n) : mesh u n i ≤ 2*u := by
  by_cases hn : n = 0
  · simp [mesh,hn]; linarith
  have : (i:ℝ) ≤ n := by exact_mod_cast hi
  have hh := mul_le_mul_of_nonneg_right this (show 0 ≤ u/n by positivity)
  rw [mul_div_cancel₀ u (by exact_mod_cast hn)] at hh
  exact le_trans (add_le_add_right hh u) (by linarith)

theorem mesh_delta (hu : 0 < u) (hi : i < n) :
    0 < delta (mesh u n (i+1)) (mesh u n i) ∧
    delta (mesh u n (i+1)) (mesh u n i) ≤ 4*n*u := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  have h₁ := hu.trans_le (mesh_floor hu i n)
  have h₂ := hu.trans_le (mesh_floor hu (i+1) n)
  have he : mesh u n (i+1) - mesh u n i = u/n := by unfold mesh; push_cast; ring
  rw [delta,he]
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  have hh := mul_le_mul (mesh_cap hu hi) (mesh_cap hu hi.le) h₁.le (by positivity)
  exact hh.trans_eq (by field_simp; ring)

theorem choose_bridge {d : ℕ} (hu : 0 < u) (hi : i < n) (p : X → ℝ) (z : X → Z → ℝ) :
    let b := mesh u n i
    let a := mesh u n (i+1)
    ∃ L, Bridge p (d*delta a b) z L := by
  exact bridge (mul_nonneg (by positivity) (mesh_delta hu hi).1.le) z p

theorem scale_choice {g : ℕ → ℝ} (he : 0 ≤ e)
    (hu : 0 < u) (h : B₀ < (1+e)^n) (h0 : g 0 ≤ B₀) (hn : 1 ≤ g n) :
    ∃ i < n, mesh u n i < mesh u n (i+1) ∧
      g i ≤ (1+e)*g (i+1) ∧ 0 < delta (mesh u n (i+1)) (mesh u n i) ∧
        delta (mesh u n (i+1)) (mesh u n i) ≤ 4*n*u := by
  obtain ⟨i,hi,hg⟩ := some_step he g hn (h0.trans_lt h)
  exact ⟨i,hi,mesh_inc hu (Nat.zero_lt_of_lt hi) i,hg,mesh_delta hu hi⟩

end LogRank.Angle
