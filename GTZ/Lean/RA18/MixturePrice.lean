module

public import RA18.SparseDecodeThree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Fixed-frame price tests and the obstruction with smaller total price. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Mixture
open Matrix Finset Decoder
open scoped Classical
variable {n r : ℕ} {V : Frame n r} {w : Fin n → ℝ}


def Sharp (V : Frame n r) : Prop :=
  ∀ d : Fin n → ℝ, (∀ i, 0 < d i) → (∑ i, d i) ≤ 1 →
    ∃ J : Choice n r, principal V J.val d

theorem at_price {d : Fin n → ℝ} (hp : ∀ i, 0 < d i) (hv : Vᵀ * V = 1)
    (h : ∀ A : Frame n r, Function.Injective A.mulVec → Selects A d) :
    ∃ J : Choice n r, principal V J.val d := by
  let A := Matrix.of fun i k => (Real.sqrt (d i))⁻¹ * V i k
  have he : scaled A d = V := by
    ext i k
    simp only [scaled,A,of_apply,← mul_assoc,mul_inv_cancel₀ (Real.sqrt_pos.mpr (hp i)).ne',one_mul]
  have hi : Function.Injective A.mulVec := by
    intro x y hx
    have hz : V *ᵥ x = V *ᵥ y := by
      rw [← he]
      exact funext fun i => by rw [scaled_apply,scaled_apply,hx]
    simpa only [mulVec_mulVec,hv,one_mulVec] using congrArg Vᵀ.mulVec hz
  obtain ⟨S,hS,hs⟩ := h A hi
  exact ⟨⟨S,hS⟩,(allows_principal hv).mp (he ▸ allows hi hp hS hs)⟩

theorem sharp_of_weighted (h : Weighted r) (hv : Vᵀ * V = 1) : Sharp V :=
  fun d hp ht => at_price hp hv (fun A hi => h A d hi hp ht)

def extend (S : Finset (Fin n)) : (S → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := if h : i ∈ S then x ⟨i,h⟩ else 0
  map_add' x y := by
    funext i
    by_cases h : i ∈ S <;> simp [h]
  map_smul' a x := by
    funext i
    by_cases h : i ∈ S <;> simp [h]

theorem onto (J : Choice n r) (hw : ∀ i, 0 < w i)
    (h : principal V J.val w) (x : Fin r → ℝ) :
    ∃ f : Fin n → ℝ, (∀ i ∉ J.val, f i = 0) ∧ Vᵀ *ᵥ f = x := by
  let L := Vᵀ.mulVecLin.comp (extend J.val)
  have ho (y : J.val → ℝ) (i) (hi : i ∉ J.val) : extend J.val y i = 0 := by
    simp [extend,hi]
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro y hy
    have hl := h (extend J.val y) (ho y)
    change Vᵀ *ᵥ extend J.val y = 0 at hy
    rw [hy,(sq_zero_iff _).mpr rfl] at hl
    funext i
    have hn (j : Fin n) : 0 ≤ w j * (extend J.val y j)^2 :=
      mul_nonneg (hw j).le (sq_nonneg _)
    have hz := le_antisymm ((single_le_sum (fun j (_ : j ∈ univ) => hn j)
      (mem_univ i.val)).trans hl) (hn i.val)
    have hs := (mul_eq_zero.mp hz).resolve_left (hw i.val).ne'
    simpa [extend,i.property] using hs
  have hb : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp only [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe,J.property])).mp hi
  obtain ⟨y,hy⟩ := hb x
  exact ⟨extend J.val y,ho y,hy⟩

theorem weak_test (hv : Vᵀ * V = 1) (hp : ∀ i, 0 < w i)
    (ho : Boundary V w) (J : Choice n r) :
    ∃ f : Fin n → ℝ, (∀ i ∉ J.val, f i = 0) ∧ f ≠ 0 ∧
       sq (Vᵀ *ᵥ f) ≤ ∑ i, w i * f i ^ 2 := by
  by_contra! h
  have hj : principal V J.val w := by
    intro f hf
    by_cases h0 : f = 0
    · simp [h0,sq]
    exact (h f hf h0).le
  obtain ⟨x,y,hx,hy,he⟩ := ho J.val J.property.le
  rw [isometry_sq hv] at hx
  obtain ⟨f,hf,hz⟩ := onto J hp hj x
  have hh (i : Fin n) :
      2 * (f i * (V *ᵥ x) i) ≤ w i * f i ^ 2 + y i ^ 2 := by
    by_cases hi : i ∈ J.val
    · rw [he i hi]
      have hq := sq_nonneg (Real.sqrt (w i) * f i - y i)
      rw [sub_sq,mul_pow,Real.sq_sqrt (hp i).le] at hq
      linarith only [hq]
    simp [hf i hi,sq_nonneg]
  have hi := sum_le_sum (s := univ) (fun i _ => hh i)
  have hc : (∑ i, f i * (V *ᵥ x) i) = 1 := by
    change f ⬝ᵥ (V *ᵥ x) = 1
    rw [dotProduct_mulVec,← mulVec_transpose,hz,← sq_dot,hx]
  rw [← mul_sum,hc,sum_add_distrib,← show sq y = ∑ i, y i ^ 2 from rfl] at hi
  have : 1 ≤ ∑ i, w i * f i ^ 2 := by linarith only [hi,hy]
  have hn : f ≠ 0 := by
    intro h0
    rw [← hz,h0,mulVec_zero,(sq_zero_iff _).mpr rfl] at hx
    exact zero_ne_one hx
  have ht := h f hf hn
  rw [hz,hx] at ht
  exact ht.not_ge this

theorem sharp_excludes (hv : Vᵀ * V = 1) (h : Sharp V)
    (hp : ∀ i, 0 < w i) (ht : (∑ i, w i) < 1) (ho : Boundary V w) : False := by
  let a := 2 - ∑ i, w i
  have hu : 1 < a := by unfold a; linarith
  have ha : 0 < a := zero_lt_one.trans hu
  have hd (i) := mul_pos ha (hp i)
  have hs : (∑ i, a * w i) ≤ 1 := by
    rw [← mul_sum]
    unfold a
    nlinarith only [sq_nonneg (1 - ∑ i, w i)]
  obtain ⟨J,hj⟩ := h (fun i => a * w i) hd hs
  obtain ⟨f,hf,hn,he⟩ := weak_test hv hp ho J
  have hb := (hj f hf).trans he
  simp only [mul_assoc,← mul_sum] at hb
  obtain ⟨i,hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra! hz
    exact hn (funext hz)
  have hz := sum_pos' (s := univ) (fun j _ => mul_nonneg (hp j).le (sq_nonneg (f j)))
    ⟨i,mem_univ _,mul_pos (hp i) (sq_pos_of_ne_zero hi)⟩
  exact (lt_mul_of_one_lt_left hz hu).not_ge hb

theorem bad_not_sharp {T : Finset (Finset (Fin n))} (h : Bad V T) : ¬ Sharp V :=
  fun hs => sharp_excludes h.1 hs h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2

end RA18.Weight.Mixture
