module

public import RankCompetition.NR01.ShadowBelt
public import RankCompetition.NR01.ShadowResidue

/-!
# The cyclic order restricts to every face of a completely visible slice
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)} {b : I → ℝ}

namespace FiveSlice

variable (F : FiveSlice W b) {x y : Points W b} {i j : I}

include F in
theorem exposed_pair {S : Finset I} (hx : S ⊆ active x.val) (hy : S ⊆ active y.val)
    (hne : x ≠ y) (f : (I → ℝ) →ₗ[ℝ] ℝ) (h : f x.val = f y.val)
    (hmax : ∀ z : Points W b, S ⊆ active z.val → z ≠ x → z ≠ y → f z.val < f x.val) :
    Linked x y := by
  obtain ⟨D,hd⟩ := directions_of_basis F.full.simple
  by_contra hno
  have lt (k : I) (hk : k ∈ active x.val) (hk' : k ∉ active y.val) : f (D x k) < 0 := by
    obtain ⟨v,t,ht,he,hv,hkall,_⟩ := hd.pivot F.ray x hk
    have hvs : S ⊆ active v.val := fun _ hs => hkall _ (hx hs) (fun e => hk' (e ▸ hy hs))
    have hl : Linked x v := ⟨k,hk,hv,hkall⟩
    have hm := hmax v hvs hl.ne.symm (fun e => hno (e ▸ hl))
    rw [he,map_add,map_smul,smul_eq_mul] at hm
    exact neg_of_mul_neg_right (by linarith : t * f (D x k) < 0) ht.le
  have hex : ∃ k ∈ active x.val, k ∉ active y.val := by
    by_contra! hh
    exact hne (Subtype.ext (x.property.unique y.property.1.1 fun k => hh k))
  have hf : f (y.val - x.val) < 0 := by
    rw [hd.decompose x y,map_sum]
    apply sum_neg'
    · intro k hk
      rw [map_smul,smul_eq_mul]
      by_cases hky : k ∈ active y.val
      · rw [mem_active.mp hky,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (y.property.1.2 k) (lt k hk hky).le
    obtain ⟨k,hk,hn⟩ := hex
    refine ⟨k,hk,?_⟩
    rw [map_smul,smul_eq_mul]
    exact mul_neg_of_pos_of_neg (pos_of_off hn) (lt k hk hn)
  rw [map_sub,h,sub_self] at hf
  exact lt_irrefl _ hf

end FiveSlice

structure Wheel (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) where
  index : Points W b ≃ Fin 42
  proj : (I → ℝ) →ₗ[ℝ] ℂ
  law : ∀ x : Points W b, proj x.val = Gon.root (index x)

namespace Wheel

open Real
variable (C : Wheel W b) (F : FiveSlice W b)
  {x y z : Points W b}

def direction (a : ℝ) : (I → ℝ) →ₗ[ℝ] ℝ :=
  cos a • (Complex.reLm.comp C.proj) + sin a • (Complex.imLm.comp C.proj)

theorem eval_dir (a : ℝ) (x : Points W b) :
    C.direction a x.val = cos (Gon.ray (C.index x) - a) := by
  simp [direction,C.law,cos_sub,mul_comm]

private theorem arc_strict {r t : ℝ} (hr : 0 ≤ r) (ht : r < t) (hb : t < 2 * π - r) :
    cos t < cos r := by
  by_cases h : t ≤ π
  · exact cos_lt_cos_of_nonneg_of_le_pi hr h ht
  rw [← cos_two_pi_sub t]
  exact cos_lt_cos_of_nonneg_of_le_pi hr (by linarith) (by linarith)

private theorem turn_lt {i j : Fin 42} (h : i < j) : Gon.ray i < Gon.ray j := by
  unfold Gon.ray
  have h' : (i.val : ℝ) < j.val := by exact_mod_cast h
  exact mul_lt_mul_of_pos_right (by linarith) (positive_step (by decide))

private theorem turn_range (i : Fin 42) : 0 ≤ Gon.ray i ∧ Gon.ray i < 2 * π := by
  have hn := positive_step (by decide : 0 < 42)
  have h : (i.val : ℝ) < (42 : ℕ) := by exact_mod_cast i.isLt
  unfold Gon.ray
  constructor
  · positivity
  nlinarith [mul_lt_mul_of_pos_right h hn,full_turn (by decide : 0 < 42)]

theorem secant (h : C.index x < C.index y) :
    ∃ f : (I → ℝ) →ₗ[ℝ] ℝ, f x.val = f y.val ∧
      (∀ u : Points W b, C.index x < C.index u → C.index u < C.index y → f x.val < f u.val) ∧
      (∀ u : Points W b, C.index u < C.index x ∨ C.index y < C.index u → f u.val < f x.val) := by
  let a := (Gon.ray (C.index x) + Gon.ray (C.index y)) / 2
  let r := (Gon.ray (C.index y) - Gon.ray (C.index x)) / 2
  have he := turn_lt h
  have rx := turn_range (C.index x)
  have ry := turn_range (C.index y)
  have hr : 0 ≤ r := by unfold r; linarith
  have hx : Gon.ray (C.index x) - a = -r := by unfold a r; ring
  have hy : Gon.ray (C.index y) - a = r := by unfold a r; ring
  refine ⟨C.direction a,?_,?_,?_⟩
  · rw [C.eval_dir,C.eval_dir,hx,hy,cos_neg]
  · intro u hxu huy
    rw [C.eval_dir,C.eval_dir,hx,cos_neg]
    have h1 := turn_lt hxu
    have h2 := turn_lt huy
    by_cases ht : 0 ≤ Gon.ray (C.index u) - a
    · exact cos_lt_cos_of_nonneg_of_le_pi ht (by linarith) (by linarith)
    rw [← cos_neg (Gon.ray (C.index u) - a)]
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  intro u hu
  rw [C.eval_dir,C.eval_dir,hx,cos_neg]
  have ru := turn_range (C.index u)
  rcases hu with h'|h'
  · rw [← cos_neg (Gon.ray (C.index u) - a)]
    exact arc_strict hr (by linarith [turn_lt h']) (by linarith)
  exact arc_strict hr (by linarith [turn_lt h']) (by linarith)

include F in
theorem consecutive {S : Finset I} (hx : S ⊆ active x.val) (hy : S ⊆ active y.val)
    (h : C.index x < C.index y)
    (gap : (∀ z : Points W b, S ⊆ active z.val →
      ¬(C.index x < C.index z ∧ C.index z < C.index y)) ∨
      (∀ z : Points W b, S ⊆ active z.val →
      ¬(C.index z < C.index x ∨ C.index y < C.index z))) : Linked x y := by
  obtain ⟨f,he,h1,h2⟩ := C.secant h
  have ne : x ≠ y := fun e => h.ne (congrArg _ e)
  rcases gap with hg|hg
  · apply F.exposed_pair hx hy ne f he
    intro z hz hz1 hz2
    have hn := hg z hz
    have := C.index.injective.ne hz1
    have := C.index.injective.ne hz2
    exact h2 z (by omega)
  apply F.exposed_pair hx hy ne (-f) (by simp [he])
  intro z hz hz1 hz2
  have hn := hg z hz
  have := C.index.injective.ne hz1
  have := C.index.injective.ne hz2
  exact neg_lt_neg (h1 z (by omega) (by omega))

end Wheel
end RankCompetition.NR01.Odd.Slice
