module

public import LogRank.GaussianLabels

/-! Every directional cost lies between the square of the readout at
the anchor and that square plus the cost of a linear interpolant. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {F : Matrix X I ℝ} {S₀ S₁ : X → Matrix X I ℝ}

theorem Fit.on_vector (h : Fit z t F S₁) (x : X) (v : I → ℝ) :
    kernel t z *ᵥ (S₁ x *ᵥ v) = target z x t (F *ᵥ v) := by
  rw [mulVec_mulVec]
  funext i
  simp only [target,mulVec,dotProduct,h x i,Finset.mul_sum,mul_assoc]

theorem Fit.at_anchor (h : Fit z t F S₁) (x : X) (v : I → ℝ) :
    ∑ i, localize z x t (S₁ x *ᵥ v) i = (F *ᵥ v) x := by
  have hx := congrFun (h.on_vector x v) x
  rw [target,show kernel t z x x = 1 from g_diag t (z x),one_mul] at hx
  refine Eq.trans ?_ hx
  exact sum_congr rfl fun i _ => congrArg (· * (S₁ x *ᵥ v) i) (g_flip t (z i) (z x))

theorem on_bill (t : ℝ) (z : X → Z → ℝ) (S : X → Matrix X I ℝ) (x : X) (v : I → ℝ) :
    v ⬝ᵥ bill z t S x *ᵥ v = (S x *ᵥ v) ⬝ᵥ kernel t z *ᵥ (S x *ᵥ v) := by
  rw [bill,Matrix.mul_assoc,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
    transpose_transpose,← mulVec_mulVec]

theorem Fit.cost_floor (h : Fit z t F S₁) (ht : 0 ≤ t) (x : X) (v : I → ℝ) :
    ((F *ᵥ v) x)^2 ≤ v ⬝ᵥ bill z t S₁ x *ᵥ v := by
  have hh := initial ht z x (S₁ x *ᵥ v)
  dsimp only at hh
  rw [on_bill,← h.at_anchor]
  exact (le_add_of_nonneg_right (mul_nonneg ht (nn _))).trans hh

theorem Fit.cost_cap (h : Fit z t F S₁) (ht : 0 < t) (x : X) (v : I → ℝ)
    (W : Matrix Z I ℝ) (hf : Matrix.of z * W = F) :
    v ⬝ᵥ bill z t S₁ x *ᵥ v ≤ ((F *ᵥ v) x)^2 + ((W *ᵥ v) ⬝ᵥ (W *ᵥ v))/t := by
  let u := S₁ x *ᵥ v
  let w := W *ᵥ v
  let m := (stepData z x)ᵀ *ᵥ localize z x t u
  have hv : F *ᵥ v = fun i => z i ⬝ᵥ w := by rw [← hf,← mulVec_mulVec]; rfl
  have he : u ⬝ᵥ kernel t z *ᵥ u = ((F *ᵥ v) x)^2 + m ⬝ᵥ w := by
    rw [show kernel t z *ᵥ u = _ from h.on_vector x v,hv,pair_target]
    change (∑ i, localize z x t (S₁ x *ᵥ v) i) * (z x ⬝ᵥ w) + _ = _
    rw [h.at_anchor,hv,sq]
  have hh := initial ht.le z x u
  dsimp only at hh
  rw [he,show ∑ i, localize z x t u i = _ from h.at_anchor x v] at hh
  have hd : t * (m ⬝ᵥ m) ≤ m ⬝ᵥ w := le_of_add_le_add_left hh
  have hn := nn (w - t • m)
  rw [variance] at hn
  rw [on_bill,he]
  apply add_le_add_right
  apply (le_div_iff₀ ht).mpr
  change (m ⬝ᵥ w)*t ≤ w ⬝ᵥ w
  linarith only [hn,mul_le_mul_of_nonneg_left hd ht.le]

omit [Fintype X] in
theorem Match.compare {K : Matrix X X ℝ} {U V : X → Matrix J I ℝ}
    (h : Match K U V) (hk : ∀ x, K x x = 1) (x) (v : I → ℝ) :
    v ⬝ᵥ ((V x)ᵀ * V x) *ᵥ v ≤ v ⬝ᵥ ((U x)ᵀ * U x) *ᵥ v := by
  have he : (U x)ᵀ * V x = (V x)ᵀ * V x := by rw [h x x,hk,one_smul]
  have he' := congrArg Matrix.transpose he
  rw [transpose_mul,transpose_mul,transpose_transpose,transpose_transpose] at he'
  have hh := (transpose_pos (U x - V x)).dotProduct_mulVec_nonneg v
  rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,he,he',sub_self,
    sub_zero,sub_mulVec,dotProduct_sub] at hh
  simpa only [star_trivial,sub_nonneg] using hh

theorem Fit.compare (h : Fit z b F S₀) (h' : Fit z a F S₁) (hb : 0 ≤ b)
    (hab : b < a) (x : X) (v : I → ℝ) :
    v ⬝ᵥ bill z a S₁ x *ᵥ v ≤ v ⬝ᵥ bill z b S₀ x *ᵥ v := by
  obtain ⟨U,V,hm,hu,hv⟩ := frames hb hab h h'
  rw [← hu,← hv]
  exact hm.compare (fun _ => g_diag _ _) x v

end LogRank.Angle
