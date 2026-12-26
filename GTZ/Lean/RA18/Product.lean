module

public import RA18.One

/-! A weighted product inequality for complementary affine spaces. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset

namespace RA18

variable {ι : Type*} [Fintype ι] {V : Submodule ℝ (ι → ℝ)} (f : V →ₗ[ℝ] ℝ)

theorem energy_pos_of_slice (w : ι → ℝ) (hw : ∀ i, 0 < w i) {x : ι → ℝ}
    (hx : Slice f x) : 0 < energy w x := by
  have ne : ∃ i, x i ≠ 0 := by
    by_contra! hh
    have hz : x = 0 := funext hh
    subst x
    obtain ⟨hm,he⟩ := hx
    exact one_ne_zero (he.symm.trans (map_zero f))
  obtain ⟨i,hi⟩ := ne
  exact sum_pos' (fun j _ => mul_nonneg (hw j).le (sq_nonneg _))
    ⟨i,mem_univ i,mul_pos (hw i) (sq_pos_of_ne_zero hi)⟩

theorem min_basic {P : (ι → ℝ) → Prop} (hs : Flat P) (hx : ∃ x, P x)
    (G : (ι → ℝ) → ℝ) :
    ∃ x, Basic P x ∧ ∀ y, Basic P y → G x ≤ G y := by
  classical
  obtain ⟨u,hu⟩ := hx
  obtain ⟨z,hz,-⟩ := reduce hs 0 (fun _ => le_rfl) u hu
  let K := {x // Basic P x}
  let _ : Finite K := finite_basic P
  let _ : Fintype K := Fintype.ofFinite _
  obtain ⟨x,_,hm⟩ := univ.exists_min_image (fun j : K => G j.val) ⟨⟨z,hz⟩,mem_univ _⟩
  exact ⟨x.val,x.property,fun y hy => hm ⟨y,hy⟩ (mem_univ _)⟩

/-- The minimal weighted squared length on the basic points of the slice
times the minimal squared length of a basic dual representation is bounded
by the sum of the weights. -/
theorem basic_product (hne : ∃ x, Slice f x) (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ x y, Basic (Slice f) x ∧ Basic (Reps f) y ∧
      (∀ u, Basic (Slice f) u → energy w x ≤ energy w u) ∧
      (∀ v, Basic (Reps f) v → ∑ i, y i ^ 2 ≤ ∑ i, v i ^ 2) ∧
      energy w x * (∑ i, y i ^ 2) ≤ ∑ i, w i := by
  obtain ⟨x,hx,hmin⟩ := min_basic (flat_slice f) hne (energy w)
  have hpos := energy_pos_of_slice f w hw hx.1
  obtain ⟨z,hz,hle⟩ := one_direction f hne w (fun i => (hw i).le) _ hpos hmin
  obtain ⟨y,hy,hymin⟩ := min_basic (flat_reps f) ⟨z,hz.1⟩ (fun v => ∑ i, v i ^ 2)
  exact ⟨x,y,hx,hy,hmin,hymin,(mul_le_mul_of_nonneg_left (hymin z hz) hpos.le).trans hle⟩

theorem counting_product (hne : ∃ x, Slice f x) :
    ∃ x y, Basic (Slice f) x ∧ Basic (Reps f) y ∧
      (∑ i, x i ^ 2) * (∑ i, y i ^ 2) ≤ Fintype.card ι := by
  obtain ⟨x,y,hx,hy,_,_,h⟩ := basic_product f hne (fun _ => 1) fun _ => one_pos
  exact ⟨x,y,hx,hy,by simpa [energy] using h⟩

theorem no_strict_scalar_gap (hne : ∃ x, Slice f x) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (r : ℝ) (hr : 0 < r) (hd : ∀ x, Basic (Slice f) x → r ≤ energy w x) :
    ∃ y, Basic (Reps f) y ∧ ∑ i, y i ^ 2 ≤ 1 / r := by
  obtain ⟨y,hy,hb⟩ := one_direction f hne w (fun i => (hw i).le) r hr hd
  exact ⟨y,hy,(le_div_iff₀ hr).mpr (by rw [mul_comm]; exact hb.trans_eq hs)⟩

end RA18
