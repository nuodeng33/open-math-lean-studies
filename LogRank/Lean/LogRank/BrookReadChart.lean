module

public import LogRank.BrookReadFusion

/-! Uniform geometric control of the nonlinear correction and the stabilized chart. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : Type} [CommRing R] [Algebra ℝ R] {P : Ideal R}
    {d n : ℕ} {s : I → R} {x y : J → R} {z : K → R} {A B C : ℝ}

variable {M : Matrix J (J × J) ℝ} {W V : J → ℝ}

private theorem fac_inv_abs (n : ℕ) : |((n.factorial:ℝ)⁻¹)| ≤ 1 := by
  rw [abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast n.factorial_pos)

theorem ReadPrice.series_tail (hs : Deep P 1 s) (hp : P^(d+1) = ⊥)
    (ha : 64 ≤ A) (hm : Cost M 16) (hx : ReadPrice d A s x 4) (n j : ℕ) :
    ReadPrice d A s
      (∑ i ∈ range n, ((i+j+1).factorial:ℝ)⁻¹ • strand M x (i+j))
      (16*(1/16)^j) := by
  induction n generalizing j with
  | zero =>
    rw [range_zero,sum_empty]
    exact (ReadPrice.zero d A s).mono (by positivity)
  | succ n ih =>
    rw [sum_range_succ']
    have ht := ih (j+1)
    have hu := (ReadPrice.strand_le hs hp ha hm hx j).scale (fac_inv_abs (j+1))
    simp only [Nat.succ_add,Nat.add_succ,zero_add]
    apply (ht.add hu).mono
    rw [pow_succ]
    linarith only [show (0:ℝ) ≤ (1/16:ℝ)^j by positivity]

theorem ReadPrice.correction (hs : Deep P 1 s) (hp : P^(d+1) = ⊥)
    (ha : 64 ≤ A) (hm : Cost M 16) (hx : ReadPrice d A s x 4) (hd : 0 < d) :
    ReadPrice d A s (series M d x - x) 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [series_head,add_sub_cancel_left]
  apply (ReadPrice.series_tail hs hp ha hm hx m 1).mono
  norm_num

theorem ReadPrice.build_le (hs : Deep P 1 s) (hp : P^(d+1) = ⊥)
    (ha : 64 ≤ A) (hm : Cost M 16) (hW : ∀ i, |W i| ≤ 1)
    (hx : ReadPrice d A s (tint W x) 1) (hd : 0 < d) (n : ℕ) :
    ReadPrice d A s (build M d W x n) 4 := by
  induction n with
  | zero =>
    rw [build]
    exact (ReadPrice.zero d A s).mono (by norm_num)
  | succ n ih =>
    rw [build,tint_sub]
    have hh := (ReadPrice.correction hs hp ha hm ih hd).tint_one hW
    exact (hx.sub hh).mono (by norm_num)

theorem chart_head_price (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (ha : 64 ≤ A) (hm : Cost M 16) (hW : ∀ i, 0 ≤ W i ∧ W i ≤ 1)
    (hV : ∀ i, 1/2 ≤ V i ∧ V i ≤ 1) (hd : 0 < d) :
    ReadPrice d A (tint W x) (tint V (chart M d W x)) 4 := by
  have hw (i : J) : |W i| ≤ 1 := by rw [abs_of_nonneg (hW i).1]; exact (hW i).2
  have hv (i : J) : |V i| ≤ 1 := by
    rw [abs_of_nonneg (by linarith only [(hV i).1])]
    exact (hV i).2
  exact (ReadPrice.build_le (hx.tint_of W) hp ha hm hw (ReadPrice.source _ _ _) hd d).tint_one hv

theorem unchart_head_price (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (ha : 64 ≤ A) (hm : Cost M 16) (hW : ∀ i, 0 ≤ W i ∧ W i ≤ 1)
    (hV : ∀ i, 1/2 ≤ V i ∧ V i ≤ 1) (hd : 0 < d) :
    ReadPrice d A (tint V (chart M d W x)) (tint W x) 10 := by
  let u := chart M d W x
  have hs : Deep P 1 (tint V u) := (hx.chart_pos M d W).tint_of V
  have hw (i : J) : |W i| ≤ 1 := by rw [abs_of_nonneg (hW i).1]; exact (hW i).2
  have hi (i : J) : 0 < V i := by linarith only [(hV i).1]
  have hI (i : J) : ((V i)⁻¹)^2 ≤ 4 := by
    have hv : (V i)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ (hi i)).mpr (by linarith only [(hV i).1])
    exact (pow_le_pow_left₀ (inv_nonneg.mpr (hi i).le) hv 2).trans (by norm_num)
  have hu : ReadPrice d A (tint V u) u 4 := by
    have h := (ReadPrice.source d A (tint V u)).tint_le (u := fun i => (V i)⁻¹)
      (by norm_num : (0:ℝ) ≤ 4) hI
    have he : tint (fun i => (V i)⁻¹) (tint V u) = u := by
      funext i
      exact inv_smul_smul₀ (hi i).ne' (u i)
    rwa [he,mul_one] at h
  have hh := (ReadPrice.correction hs hp ha hm hu hd).tint_one hw
  have he : tint W x = u + tint W (series M d u - u) := by
    have hfix : u = tint W (x - (series M d u - u)) := chart_fixed hx hd hp M W
    rw [tint_sub] at hfix
    exact (eq_sub_iff_add_eq.mp hfix).symm
  exact he.symm ▸ (hu.add hh).mono (by norm_num : (2:ℝ)*(4+1) ≤ 10)

end LogRank.Square.Fast.Brook
