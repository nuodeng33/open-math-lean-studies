module

public import RankCompetition.NR01.SkewSystem

/-!
Reciprocal rescaling puts both averages at one positive vector without increasing the width.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Real
open RankCompetition.NR01.Odd.Gon
open scoped Classical
namespace RankCompetition.NR01.Skew

variable {n r : ℕ}

structure Balanced (n r : ℕ) where
  X : Fin n → Vec r
  Y : Fin n → Vec r
  x_nn : ∀ i k, 0 ≤ X i k
  y_nn : ∀ i k, 0 ≤ Y i k
  m : Vec r
  pos : ∀ k, 0 < m k
  sumX : (∑ i, X i) = (n : ℝ) • m
  sumY : (∑ i, Y i) = (n : ℝ) • m
  prod : ∀ i j, Y i ⬝ᵥ X j = 1 - form (tan (theta n)) (root i) (root j)

theorem balanced (hn : 3 ≤ n) (hf : Factors (slack n) r) : Nonempty (Balanced n r) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨p⟩ := Odd.Pair.of_factors hn hf
  let c := cos (theta n)
  have hc : 0 < c := Odd.Gon.cos_pos hn
  let A := p.flip.base
  let B := p.base
  have ha : ∀ k, 0 < A k := p.flip.base_pos
  have hb : ∀ k, 0 < B k := p.base_pos
  let d := fun i => √(A i / (c * B i))
  have hd : ∀ k, 0 < d k := fun k => sqrt_pos_of_pos (div_pos (ha k) (mul_pos hc (hb k)))
  let X := fun (i : Fin n) k => d k * p.H i k
  let Y := fun (i : Fin n) k => p.U i.rev k / (c*d k)
  let m := fun k => d k * B k
  have hs : ∀ k, A k / (c*d k) = m k := by
    intro k
    have hq : d k ^ 2 = A k/(c*B k) :=
      Real.sq_sqrt (div_pos (ha k) (mul_pos hc (hb k))).le
    rw [div_eq_iff (mul_pos hc (hd k)).ne']
    unfold m
    linear_combination -((eq_div_iff (mul_pos hc (hb k)).ne').mp hq)
  have hv : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  refine ⟨⟨X,Y,fun i k => mul_nonneg (hd k).le (p.h_nn i k),
    fun i k => div_nonneg (p.u_nn _ _) (mul_pos hc (hd k)).le, m,
    fun k => mul_pos (hd k) (hb k), ?_, ?_, ?_⟩⟩
  · funext k
    simp only [X,m,B,Odd.Pair.base,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← mul_sum]
    field_simp
  · funext k
    rw [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← hs]
    have hh : ∑ i : Fin n, p.U i.rev k = ∑ i : Fin n, p.U i k :=
      Equiv.sum_comp Fin.revPerm (fun i => p.U i k)
    simp only [Y,← Finset.sum_div,hh,A,Odd.Pair.base,Odd.Pair.flip,Pi.smul_apply,
      smul_eq_mul,Finset.sum_apply]
    field_simp
  · intro i j
    calc
      Y i ⬝ᵥ X j = (∑ k, p.U i.rev k * p.H j k)/c := by
        rw [Finset.sum_div]
        refine sum_congr rfl ?_
        intro k _
        have := (hd k).ne'
        unfold X Y
        field_simp
      _ = _ := by
        rw [p.prod,← rev_entry, Fin.rev_rev,slack_form hn]
        exact mul_div_cancel_left₀ _ hc.ne'

end RankCompetition.NR01.Skew
