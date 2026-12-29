module

public import LogRank.DualBandDual

/-! For any two proper subspaces a single bit word forces both errors. A spare codimension raises the threshold. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DualBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure RealMenu StructureCompetition
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

open Module
variable [Fintype X] {U V : Submodule ℝ (X → ℝ)} {x : X → ℝ} {r : ℝ} {w : X → Bool}

def Fails (U : Submodule ℝ (X → ℝ)) (w : X → Bool) (r : ℝ) :=
  ∀ v ∈ U, ∃ i, r ≤ |(if w i then (1:ℝ) else 0)-v i|

theorem Normal.fails (hx : Normal U x r) (hr : 0 < r) (hw : 1 ≤ |val w x|) :
    Fails U w (1/r) := by
  intro v hv
  by_contra! hn
  let u (i : X) := (if w i then (1:ℝ) else 0)-v i
  have he : val w x = ∑ i, x i*u i := by
    simp only [val,u,mul_sub,sum_sub_distrib,hx.2 v hv,sub_zero]
  have hnz : ∃ i, 0 < |x i| := by
    by_contra! h
    have hh : ∑ i, |x i| ≤ 0 := sum_nonpos fun i _ => h i
    rw [hx.1] at hh
    exact hr.not_ge hh
  obtain ⟨i,hp⟩ := hnz
  have hh : |val w x| < 1 := by
    calc
      _ ≤ ∑ i, |x i * u i| := by rw [he];exact abs_sum_le_sum_abs _ _
      _ < ∑ i, |x i| * (1/r) := by
        apply sum_lt_sum
        · intro j _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hn j).le (abs_nonneg _)
        exact ⟨i,mem_univ _,by rw [abs_mul];exact mul_lt_mul_of_pos_left (hn i) hp⟩
      _ = 1 := by rw [← sum_mul,hx.1,mul_one_div,div_self hr.ne']
  exact hw.not_gt hh

theorem asymmetric (hu : finrank ℝ U < Fintype.card X) (hv : finrank ℝ V < Fintype.card X) :
    ∃ w, Fails U w (1/6) ∧ Fails V w (1/4) := by
  obtain ⟨x,hx⟩ := normal hu (show (0:ℝ)<6 by norm_num)
  obtain ⟨y,hy⟩ := normal hv (show (0:ℝ)<4 by norm_num)
  obtain ⟨w,hw,hw'⟩ := pair (x := x) hy.1 (Or.inl hx.1)
  exact ⟨w,hx.fails (by norm_num) hw,hy.fails (by norm_num) hw'⟩

theorem spare (hu : finrank ℝ U+1 < Fintype.card X) (hv : finrank ℝ V < Fintype.card X) :
    ∃ w, Fails U w (1/4) ∧ Fails V w (1/4) := by
  obtain ⟨y,hy⟩ := normal hv (show (0:ℝ)<4 by norm_num)
  obtain ⟨x,hx,he⟩ := normal_kill hu (spin y)
  obtain ⟨w,hw,hw'⟩ := pair (x := x) hy.1 (Or.inr ⟨hx.1,he⟩)
  exact ⟨w,hx.fails (by norm_num) hw,hy.fails (by norm_num) hw'⟩

end LogRank.DualBand
