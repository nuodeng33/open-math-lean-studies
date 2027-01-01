module

public import LogRank.CanopyEasyBase

/-! With every entry marked, the column expense is linear in the logarithmic rank bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyEasy

open Finset Real Matrix Compression Moment LogRankConjecture
open scoped Classical
variable {H X Y : Type} [Fintype H] [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {U V : Finset X} {T W : Finset Y}
    {x : X → H → ℝ} {y : Y → H → ℝ} {r n u : ℕ} {c L : ℝ}

theorem rows_le (hn : 16 ≤ n) (hu : 0 < u) :
    Beacon.rows n u 1 n 0 ≤ 2^42*n^4*u := by
  have hn' : 0 < n := by omega
  have h₁ : n ≤ n^4*u :=
    (Nat.le_self_pow (by decide : 4 ≠ 0) n).trans (Nat.le_mul_of_pos_right _ hu)
  have h₂ : n^3*u ≤ n^4*u :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn' (by decide : 3 ≤ 4))
  rw [Beacon.rows,Beacon.depth]
  linarith only [hn,h₁,h₂]

theorem cols_eq (n : ℕ) : Beacon.cols n 0 = 80*n := by
  rw [Beacon.cols]
  ring

theorem on_subtype (h : Canopy.Fit f U T c x y) (hf : (commMatrix f).rank ≤ r)
    (hl : 16 ≤ n) (hr : r+1 ≤ 2^n) (hu : (c⁻¹)^2 ≤ (u:ℝ)) :
    ∃ (V : Finset U) (W : Finset T) (b : Bool),
      U.card ≤ 2^(2^42*n^4*u)*V.card ∧ T.card ≤ 2^(80*n)*W.card ∧
      ∀ i ∈ V, ∀ j ∈ W, f i j = b := by
  have : Nonempty U := h.row.coe_sort
  have : Nonempty T := h.col.coe_sort
  let g (i : U) (j : T) := f i j
  have hg : (commMatrix g).rank ≤ r :=
    (Matrix.rank_submatrix_le (commMatrix f) (fun i : U => i.val)
      (fun j : T => j.val)).trans hf
  have hc := h.pos
  have hp : 0 < u := Nat.cast_pos (α := ℝ) |>.mp ((by positivity : 0 < (c⁻¹)^2).trans_le hu)
  obtain ⟨d,z,v,hd,hw⟩ := h.compressed hf
  obtain ⟨V,W,b,hV,hW,hh⟩ := Beacon.masked (f := g) (E := 1) (q := 0)
    (P := fun _ => univ) (z := fun i : U => z i) hl hr hg (le_refl n)
    (by rw [Fintype.card_fin]; exact hd.trans hr)
    (fun i => by rw [Nat.cast_one]; exact hw.left i i.2)
    hp (fun _ => by simp) (fun i j _ => cheap hw hu i j)
  rw [Fintype.card_coe] at hV hW
  rw [cols_eq] at hW
  exact ⟨V,W,b,hV.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (rows_le hl hp))),hW,hh⟩

end LogRank.CanopyEasy
