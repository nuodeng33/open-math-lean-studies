module

public import LogRank.ReadoutCuts
public import LogRank.ProjectionTrace

/-! A diagonally concentrated coupling requires many directions in
any positive approximation of its Gram matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


theorem trace_mixed (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A*B).trace := by
  classical
  obtain ⟨C,hc,he⟩ := root_exists ha
  have hh := (sandwich hb C).trace_nonneg
  rw [sym hc,trace_mul_comm,← Matrix.mul_assoc,he] at hh
  exact hh

theorem trace_projection (h : Pᵀ = P) (he : P*P = P)
    (hb : (A-B).PosSemidef) (hp : P*B = B) :
    B.trace ≤ (P*A).trace := by
  have hh : P.PosSemidef := he ▸ psd_square h
  have hm := trace_mixed hh hb
  rw [Matrix.mul_sub,hp,trace_sub] at hm
  exact sub_nonneg.mp hm

theorem mass_project (h : Pᵀ = P) (he : P*P = P)
    (hb : (A*Aᵀ-B).PosSemidef) (hp : P*B = B) :
    mass (A-P*A) ≤ mass A - B.trace := by
  have h₁ : mass (P*A) = (P*(A*Aᵀ)).trace := by
    rw [mass,transpose_mul,h,← Matrix.mul_assoc,trace_mul_comm _ P,← Matrix.mul_assoc,
      ← Matrix.mul_assoc,he,Matrix.mul_assoc]
  rw [mass_diff,h₁,transpose_mul,h,← Matrix.mul_assoc A Aᵀ P,trace_mul_comm (A*Aᵀ)]
  linarith only [trace_projection h he hb hp]

theorem success_split (A B : Matrix I I ℝ) :
    success A ≤ 2 * success B + 2 * mass (A-B) := by
  rw [success,success,mass_sum,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hh := single_le_sum (s := univ) (f := fun j => ((A-B) i j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  rw [Matrix.sub_apply] at hh
  linarith only [hh,sq_nonneg (A i i - 2*B i i)]

theorem success_low {b : ℝ} (h : Pᵀ = P) (he : P*P = P)
    (ha : ∀ i, ∑ j, (A j i)^2 ≤ b) :
    success (P*A) ≤ b * (P.rank:ℝ) := by
  have hm : mass P = (P.rank:ℝ) := by
    rw [mass,h,he,OrthogonalBound.trace P he]
  rw [← hm,mass_sum,Finset.mul_sum,success]
  apply sum_le_sum
  intro i _
  have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset I) (P i) (A.col i)
  rw [Matrix.mul_apply,mul_comm b]
  simp only [col_apply] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (ha i) (sum_nonneg fun _ _ => sq_nonneg _))

theorem compression {b : ℝ} (hb : 0 ≤ b)
    (ha : ∀ i, ∑ j, (A j i)^2 ≤ b) (ht : (A*Aᵀ-B).PosSemidef) :
    success A ≤ 2*(b*(B.rank:ℝ))+2*(mass A-B.trace) := by
  obtain ⟨U,hs,he⟩ := projection B
  have hid : B*U*(B*U)=B*U := by rw [← Matrix.mul_assoc,he]
  have hr : ((B*U).rank:ℝ) ≤ (B.rank:ℝ) := by exact_mod_cast rank_mul_le_left B U
  exact (success_split A (B*U*A)).trans (add_le_add
    (mul_le_mul_of_nonneg_left ((success_low hs hid ha).trans
      (mul_le_mul_of_nonneg_left hr hb)) (by norm_num))
    (mul_le_mul_of_nonneg_left (mass_project hs hid ht he) (by norm_num)))

theorem Bridge.compression {L B : Matrix X X ℝ} (h : Bridge p t z L)
    (hp : Paths.Mass p) (hb : 0 ≤ b) (hp' : ∀ i, p i ≤ b)
    (ht : (squareAt p (kernel t z) - B).PosSemidef) :
    success L ≤ 2*(b*(B.rank:ℝ))+2*(1-B.trace) := by
  have he := Angle.compression (A := L) (B := B) hb
    (fun i => (h.cols hp.1 i).trans_le (hp' i)) (by rw [sym h.1,h.2]; exact ht)
  rwa [h.mass hp] at he

end LogRank.Angle
