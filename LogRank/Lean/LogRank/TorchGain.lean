module

public import LogRank.TorchMask

/-! A separated kernel factor improves the directional bill by its
full separation factor. The price is evaluated on the residual kernel. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Torch

open Finset Matrix LogRankConjecture Angle Compression Real

variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
    {n r m : ℕ} {a t c : ℝ} {z : X → Z → ℝ} {x : X} {f : X → Y → Bool} {w : Bool}
    {F : Matrix X I ℝ} {V : Y → I → ℝ} {A : X → Matrix X I ℝ}

theorem gain {s : X → ℝ} {K : Matrix X X ℝ} {b : ℝ} {A₀ : X → Matrix X I ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : kernel a z = (kernel b z).hadamard K) (hs : Separates K x s c)
    (h : Fit z a F A) (h₀ : Fit z b F A₀)
    {v : I → ℝ} (hz : ∀ i, s i = s x → (F *ᵥ v) i = 0) :
    (1+4*c) * (v ⬝ᵥ bill z a A x *ᵥ v) ≤ v ⬝ᵥ bill z b A₀ x *ᵥ v := by
  let u := A x *ᵥ v
  let q := A₀ x *ᵥ v
  have ho : kernel b z *ᵥ q = target z x b (F *ᵥ v) := h₀.on_vector x v
  have hn (i) (hi : s i = s x) : (kernel b z *ᵥ q) i = 0 := by
    rw [ho,target,hz i hi,mul_zero]
  have hv : (fun i => (kernel b z *ᵥ q) i * K i x) = kernel a z *ᵥ u := by
    rw [show kernel a z *ᵥ u = _ from h.on_vector x v,ho]
    funext i
    simp only [target,he,hadamard_apply]
    ring
  have hh := separated_form hs (kernel_pos hb z) hn u
  rw [hv,← he] at hh
  rw [on_bill,on_bill]
  change (1+4*c) * (u ⬝ᵥ kernel a z *ᵥ u) ≤ q ⬝ᵥ kernel b z *ᵥ q
  rcases (form_pos (kernel_pos ha z) u).eq_or_lt with hzero|hpos
  · rw [← hzero,mul_zero]
    exact form_pos (kernel_pos hb z) q
  apply le_of_mul_le_mul_right _ hpos
  linarith only [hh]

theorem repeat_gain {s : X → ℝ} (ht : 0 ≤ t) (hc : 1 ≤ 4*c)
    (ha : (m:ℝ)*t+1 ≤ a) (hs : Separates (kernel t z) x s c)
    (h : Fit z a F A) {A₀ : X → Matrix X I ℝ} (h₀ : Fit z (a-m*t) F A₀)
    {v : I → ℝ} (hz : ∀ i, s i = s x → (F *ᵥ v) i = 0) :
    (2:ℝ)^m * (v ⬝ᵥ bill z a A x *ᵥ v) ≤ v ⬝ᵥ bill z (a-m*t) A₀ x *ᵥ v := by
  have hb : 0 ≤ a-m*t := by linarith only [ha]
  have ha' : 0 ≤ a := le_trans (by positivity) ha
  have he : kernel a z = (kernel (a-m*t) z).hadamard (kernel (m*t) z) := by
    ext i j
    rw [hadamard_apply]
    change gauss a (z i) (z j) = gauss (a-m*t) (z i) (z j) * gauss (m*t) (z i) (z j)
    rw [g_add,sub_add_cancel]
  apply le_trans _ (gain ha' hb he (hs.times m) h h₀ hz)
  apply mul_le_mul_of_nonneg_right _ (form_pos (h.bill_psd ha' x) v)
  rw [repeated,show 1+4*(((1+4*c)^m-1)/4)=(1+4*c)^m by ring]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [hc]) m

end LogRank.Torch
