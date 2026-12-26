module

public import TensorFrontiers.TR10.Cubic.Upper.Primitive

/-! Matching the two types of local primitive frames. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Upper

variable {α κ γ : Type} [Fintype γ] [Fintype α]
variable {p : κ → α → ℂ} {tag : α → Option γ} {P : γ → α → α → ℂ}
  {h w : γ → κ → α → ℂ}

def rowsSingle (P : γ → α → α → ℂ) (a : γ) : α → α → Jet :=
  fun i v => pack (P a i v) 0 0 0

def rowsCommon (P : γ → α → α → ℂ) (g z : γ → α → ℂ) : α → α → Jet :=
  fun i v => pack (if v = i then 1 else 0)
    (∑ a, P a i v * g a v) (∑ a, P a i v * z a v) 0

theorem Primitives.mask_mul (H : Primitives p tag P h w) (u : κ) (a : γ) (i v : α) :
    mask tag a p u v * P a i v = p u v * P a i v := by
  by_cases hv : tag v = some a
  · simp [H.killed a i v hv]
  simp [mask, hv]

theorem Primitives.single_zero (H : Primitives p tag P h w) (a : γ) (u : κ) (i : α) :
    frame (mask tag a p) (h a) (rowsSingle P a) u i 0 = p u i := by
  simp [frame, Finset.sum_apply, rowsSingle, shift, pack, H.mask_mul, H.preserve]

theorem Primitives.single_match (H : Primitives p tag P h w) {i : α} {a : γ}
    (hs : SingleStar p h w i a) {u : κ} (hu : p u i ≠ 0) (j : α) :
    Same (primitiveJets P p h w u j) (frame (mask tag a p) (h a) (rowsSingle P a) u j) := by
  obtain ⟨h₁,h₂⟩ := variation_single hs hu j P
  apply same_pack
  · exact (H.single_zero a u j).symm
  · change variation P p h u j = _
    rw [h₁]
    simp [frame, Finset.sum_apply, rowsSingle, shift, pack]
    apply Finset.sum_congr rfl
    intro v _
    rw [mul_comm (h a u v), ← mul_assoc, ← mul_assoc, H.mask_mul]
  · change variation P p w u j = _
    rw [h₂]
    simp [frame, Finset.sum_apply, rowsSingle, shift, pack]
    apply Finset.sum_congr rfl
    intro v _
    rw [mul_comm ((h a u v)^2/2), ← mul_assoc, ← mul_assoc, H.mask_mul]

theorem Primitives.single_null (H : Primitives p tag P h w) {i : α}
    (hi : tag i = none) {u : κ} (hu : p u i = 0) (a : γ) :
    Null (frame (mask tag a p) (h a) (rowsSingle P a) u i) := by
  have hr := H.outside a i (by simp [hi])
  intro r _
  simp only [frame, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : v = i
  · simp [hv, mask, hu]
  fin_cases r <;> simp [rowsSingle, shift, pack, hr, hv]

theorem Primitives.common_null (H : Primitives p tag P h w) {i : α}
    (hi : tag i = none) {u : κ} (hu : p u i = 0) (g z : γ → α → ℂ) (s : κ → α → ℂ) :
    Null (frame p s (rowsCommon P g z) u i) := by
  have hr (a : γ) := H.outside a i (by simp [hi])
  intro r _
  simp only [frame, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_eq_zero
  intro v _
  by_cases hv : v = i
  · simp [hv, hu]
  fin_cases r <;> simp [rowsCommon, shift, pack, hr, hv]

theorem Primitives.variation_regroup (H : Primitives p tag P h w) {u : κ}
    (f : γ → κ → α → ℂ) (g : γ → α → ℂ) (s : γ → ℂ)
    (hg : ∀ v, p u v ≠ 0 → ∀ a, f a u v = g a v + s a) (i : α) :
    variation P p f u i =
      (∑ v, p u v * (∑ a, P a i v * g a v)) + (∑ a, s a) * p u i := by
  unfold variation
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun v a => p u v * (P a i v * g a v)),
      Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  conv_rhs => rhs; rw [← H.preserve a u i]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : p u v = 0
  · simp [hv]
  rw [hg v hv a]
  ring

theorem Primitives.common_match (H : Primitives p tag P h w) {u : κ}
    (g z : γ → α → ℂ) (s d : γ → ℂ)
    (hd : (∑ a, d a) = (∑ a, s a)^2/2)
    (hg : ∀ v, p u v ≠ 0 → ∀ a, h a u v = g a v + s a ∧
      w a u v = z a v + (∑ b, s b)*g a v + d a) (i : α) :
    Same (primitiveJets P p h w u i)
      (frame p (fun _ _ => ∑ a, s a) (rowsCommon P g z) u i) := by
  apply same_pack
  · simp [frame, Finset.sum_apply, rowsCommon, pack, primitiveJets, jets, shift]
  · change variation P p h u i = _
    rw [H.variation_regroup h g s (fun v hv a => (hg v hv a).1)]
    simp [frame, Finset.sum_apply, rowsCommon, pack, shift, mul_add, Finset.sum_add_distrib,
      mul_comm]
  · change variation P p w u i = _
    rw [H.variation_regroup w (fun a v => z a v + (∑ b, s b)*g a v) d
      (fun v hv a => (hg v hv a).2), hd]
    simp only [frame, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hzero : (∑ a, s a)^2/2 * p u i =
        ∑ v, p u v * ((∑ a, s a)^2/2 * if v = i then 1 else 0) := by simp [mul_comm]
    rw [hzero, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    simp [rowsCommon, shift, pack, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

end TensorFrontiers.TR10.Cubic.Upper
