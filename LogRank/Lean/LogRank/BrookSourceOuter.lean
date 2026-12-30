module

public import LogRank.BrookSourceCouple
public import LogRank.BrookSurge

/-! Estimate the outer product with the full second exponential at the same point. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real Matrix Jet Compression
open scoped Classical
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H] {d k m n : ℕ}

namespace SourceProof
variable {p : FieldOf I} {v : I → ℝ} {r : ℝ} {M : Matrix I (I × I) ℝ}

theorem outer_lift {X : J → FieldOf I} (hx : ∀ j, Within m (X j))
    (hp : Within k p) (hk : k+m ≤ d)
    (hr : 1024 * (d:ℝ) ≤ r^2) (hrp : 0 < r)
    (hm : Cost M 16) (hv : ∀ i, 1/2 ≤ v i) :
    vsq d (fun z : J × I => X z.1 * liftSeries M d r v p z.2) ≤
      16 * (d:ℝ) * joint d X p := by
  rw [joint, vsq, vsq, Fintype.sum_prod_type, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have ht := joint_lift hp (hx j) hk hr hrp hm hv
  simpa only [joint, vsq, mul_comm (X j)] using ht

theorem source_scale (M : Matrix I (I × I) ℝ) (d : ℕ) (r : ℝ) (w v β : I → ℝ)
    (p : FieldOf I) :
    vsq d (source M d r w v β p) =
      (2/r)^2 * vsq d (fun o => (↑(w o/√(β o)):ℂ) •
        couple M (surge M d r w v β p) (liftSeries M d r v p) o) := by
  rw [vsq, vsq, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [source, scaled_sq]
  rw [show 2 * w i / (r * √(β i)) = 2/r * (w i/√(β i)) by rw [div_mul_div_comm],
      mul_pow, mul_assoc]

variable {w β γ : I → ℝ}

theorem source_basic (hp : Within k p) (hk : k+k ≤ d)
    (hr : 1024 * (d:ℝ) ≤ r^2) (hrp : 0 < r) (hm : Cost M 16)
    (hw : ∀ i, |w i| ≤ 1) (hv : ∀ i, 1/2 ≤ v i)
    (hb : ∀ i, 0 < β i) (hb' : ∀ i, β i ≤ 2)
    (hg : ∀ i, β i ≤ γ i) (hl : ∀ i, 2 * (1 - w i) ≤ β i)
    (hc : ∀ X Y : I → FieldOf I,
      vsq d (fun o => (↑(w o / √(β o)):ℂ) • couple M X Y o) ≤
      (2:ℝ)^20 * vsq d (fun z : I × I => ((↑((√(β z.1))⁻¹):ℂ) • X z.1) * Y z.2)) :
    vsq d (source M d r w v β p) ≤
      (2:ℝ)^29 * (d:ℝ) / r^2 * load d γ (p*p) := by
  let X (i : I) := (↑((√(β i))⁻¹):ℂ) • surge M d r w v β p i
  have hx (i : I) : Within (k-1) (X i) := (degree_surge hp M d r w v β i).smul _
  have H : joint d X p ≤ 6 * load d γ (p*p) :=
    surge_le hp hk hr hrp hm hw hv hb hb' hg hl
  have h₀ : 0 ≤ load d γ (p*p) := load_nn (fun i => (hb i).le.trans (hg i)) d _
  have h₁ := (outer_lift hx hp (by omega : k+(k-1) ≤ d) hr hrp hm hv).trans
    (mul_le_mul_of_nonneg_left H (by positivity))
  rw [source_scale]
  refine (mul_le_mul_of_nonneg_left ((hc _ _).trans
    (mul_le_mul_of_nonneg_left h₁ (by positivity))) (sq_nonneg _)).trans ?_
  have he : (2/r)^2 * (2^20 * (16 * (d:ℝ) * (6 * load d γ (p*p)))) =
      (384 * 2^20) * ((d:ℝ) / r^2 * load d γ (p*p)) := by ring
  rw [he, mul_div_assoc, mul_assoc ((2:ℝ)^29)]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end SourceProof

end LogRank.Square.Fast.Brook
