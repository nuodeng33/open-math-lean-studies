module

public import LogRank.BrookSeries

/-! Only the linear part survives modulo the next power of the augmentation ideal. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}


theorem series_head (M : Matrix I (I × I) ℝ) (x : I → R) (d : ℕ) :
    series M (d+1) x =
      x + ∑ n ∈ range d, ((n+2).factorial:ℝ)⁻¹ • strand M x (n+1) := by
  rw [series,sum_range_succ']
  simp only [strand_zero,zero_add,Nat.factorial_one,Nat.cast_one,inv_one,one_smul]
  rw [add_comm]

theorem Deep.series_diff (hx : Deep P 1 x) (hy : Deep P 1 y)
    (hu : Deep P n (x-y)) (M : Matrix I (I × I) ℝ) (hd : 0 < d) :
    Deep P (n+1) ((series M d x - x) - (series M d y - y)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [series_head,series_head,add_sub_cancel_left,add_sub_cancel_left,← sum_sub_distrib]
  refine Deep.sum fun j _ => ?_
  rw [← smul_sub]
  exact ((hx.strand_diff hy hu M (j+1)).lower (by omega)).scale _

theorem fuse_series (M : Matrix I (I × I) ℝ) (x y : I → R) (d : ℕ) :
    fuse M x (series M d y) =
      ∑ i ∈ range d, ((i+1).factorial:ℝ)⁻¹ • fuse M x (strand M y i) := by
  change fusion M x (∑ i ∈ range d, ((i+1).factorial:ℝ)⁻¹ • strand M y i) = _
  simp only [map_sum,map_smul]
  rfl

theorem Tangent.series_of [FiniteDimensional ℝ R] (h : Law M)
    {a : ℝ → I → R} (ha : Tangent a x t) (hv : Deep P 1 (a t)) (hx : Deep P 1 x)
    (hd : 0 < d) (hp : P^(d+1) = ⊥) :
    Tangent (fun s => series M d (a s)) (x + fuse M x (series M d (a t))) t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have he := (hx.fused (hv.strand_of M d) M).vanish hp (by omega)
  rw [fuse_series,sum_range_succ,he,smul_zero,add_zero]
  simp only [series_head]
  apply ha.add
  refine Tangent.sum fun i _ => ?_
  have ht := (ha.strand_of h i).scale ((i+2).factorial:ℝ)⁻¹
  have hh : ((i+2).factorial:ℝ)⁻¹ * ((i:ℝ)+2) = ((i+1).factorial:ℝ)⁻¹ := by
    rw [Nat.factorial_succ (i+1),Nat.cast_mul,show ((↑(i+1+1):ℝ))=(i:ℝ)+2 by push_cast; ring]
    have hl : ((i+1).factorial:ℝ) ≠ 0 := by positivity
    field_simp
  rw [smul_smul,hh] at ht
  exact ht

end LogRank.Square.Fast.Brook
