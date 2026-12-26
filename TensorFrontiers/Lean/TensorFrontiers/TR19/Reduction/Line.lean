module

public import TensorFrontiers.TR19.Reduction.Forms

/-! Recover a linear map from squared inner products in every direction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q d : ℕ}

namespace Reduction

def root (Q : V a → V k → ℝ) (x : V a) (z : V k) : Prop :=
  vecSq z = vecSq x ∧ ∀ v, Q x v = (z ⬝ᵥ v)^2

def Transition (Q : V a → V k → ℝ) : Prop :=
  ∀ x z, root Q x z → ∀ y, Q y z = (x ⬝ᵥ y)^2

def mix (f : Fin a → V k) (x : V a) : V k := ∑ i, x i • f i

theorem mix_dot (f : Fin a → V k) (x : V a) (v : V k) :
    mix f x ⬝ᵥ v = ∑ i, x i * (f i ⬝ᵥ v) := by
  simp [mix, sum_dotProduct, smul_dotProduct]

theorem dot_mix (f : Fin a → V k) (x : V a) (v : V k) :
    v ⬝ᵥ mix f x = ∑ i, x i * (v ⬝ᵥ f i) := by
  simp [mix, dotProduct_sum, dotProduct_smul]

theorem q_mix (f : Fin a → V k) (v : V k) :
    Quadratic (fun x => (mix f x ⬝ᵥ v)^2) := by
  apply Quadratic.sq
  intro x y t
  simp [mix_dot, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

variable {f : Fin a → V k} {Q : V a → V k → ℝ}

def Ortho (f : Fin a → V k) : Prop :=
  ∀ i j, f i ⬝ᵥ f j = if i = j then 1 else 0

theorem Transition.ortho (ht : Transition Q) (hf : ∀ i, root Q (basis i) (f i)) :
    Ortho f := by
  intro i j
  by_cases h : i = j
  · subst j
    rw [dot_self, (hf i).1, vs_basis, ite_eq_left rfl]
  have hq := (hf i).2 (f j)
  rw [ht _ _ (hf j), basis_dot] at hq
  rw [ite_eq_right h]
  have hz : basis i j = 0 := by simp [basis, Ne.symm h]
  exact sq_eq_zero_iff.mp (by simpa [hz] using hq.symm)

theorem Ortho.isometry (h : Ortho f) (x : V a) : vecSq (mix f x) = vecSq x := by
  rw [← dot_self, mix_dot]
  unfold Ortho at h
  simp [dot_mix, h, vecSq, pow_two]

theorem Ortho.unique (h : Ortho f) (x : V a) {v : V k}
    (hv : vecSq v = vecSq x) (hi : ∀ i, v ⬝ᵥ f i = x i) : v = mix f x := by
  have H : v ⬝ᵥ mix f x = vecSq x := by simp [dot_mix, hi, vecSq, pow_two]
  apply sub_eq_zero.mp
  apply vs_zero
  rw [← dot_self (v - mix f x), sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_comm (mix f x) v, dot_self, dot_self, hv, h.isometry, H]
  ring

theorem root.neg {y : V a} {v : V k} (h : root Q y v) : root Q y (-v) := by
  constructor
  · simpa [vecSq] using h.1
  · intro x
    simp [h.2]

theorem root.scaleSign {y : V a} {v : V k} (h : root Q y v)
    {s : ℝ} (hs : s ^ 2 = 1) : root Q y (s • v) := by
  constructor
  · rw [vecSq_smul,hs,one_mul,h.1]
  · intro x
    rw [h.2,smul_dotProduct,smul_eq_mul,mul_pow,hs,one_mul]


/-- Once oriented against the root at the all-ones vector, the positive
orthant has a unique compatible lift. -/
theorem Transition.positive (ht : Transition Q) (hr : ∀ x, ∃ z, root Q x z)
    (hf : ∀ i, root Q (basis i) (f i)) {r : V k} (hg : root Q (1 : V a) r)
    (hs : ∀ i, r ⬝ᵥ f i = 1) (x : V a) (hx : ∀ i, 0 ≤ x i) :
    root Q x (mix f x) := by
  have ho := ht.ortho hf
  have hra : r = mix f (1 : V a) := ho.unique _ hg.1 hs
  have hex : ∃ w, root Q x w ∧ w ⬝ᵥ r = ∑ i, x i := by
    obtain ⟨v,hv⟩ := hr x
    have hs' : (v ⬝ᵥ r)^2 = (∑ i, x i)^2 := by
      rw [← hv.2, ht _ _ hg]
      simp [dotProduct]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs' with hs'|hs'
    · exact ⟨v,hv,hs'⟩
    · exact ⟨-v,hv.neg,by rw [neg_dotProduct,hs', neg_neg]⟩
  obtain ⟨w,hw,hsum⟩ := hex
  have hwi (i : Fin a) : w ⬝ᵥ f i ≤ x i := by
    have hsq : (w ⬝ᵥ f i)^2 = (x i)^2 := by
      rw [← hw.2, ht _ _ (hf i), basis_dot]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he|he
    · exact he.le
    · exact he.le.trans (neg_le_self (hx i))
  have he : ∑ i, w ⬝ᵥ f i = ∑ i, x i := by
    rw [hra, dot_mix] at hsum
    simpa using hsum
  have hvec := ho.unique x hw.1 fun i =>
    (Finset.sum_eq_sum_iff_of_le (fun j _ => hwi j)).mp he i (Finset.mem_univ _)
  exact hvec ▸ hw

/-- A real quadratic form is determined by its values on the positive
orthant, by applying the parallelogram identity to x⁺ and x⁻. -/
theorem Transition.lift (ht : Transition Q) (hr : ∀ x, ∃ z, root Q x z)
    (hq : ∀ v, Quadratic (fun x => Q x v))
    (hf : ∀ i, root Q (basis i) (f i)) {r : V k} (hg : root Q (1 : V a) r)
    (hs : ∀ i, r ⬝ᵥ f i = 1) (x : V a) : root Q x (mix f x) := by
  refine ⟨(ht.ortho hf).isometry x, ?_⟩
  intro v
  let y : V a := fun i => max (x i) 0
  let z := y - x
  have hy (i : Fin a) : 0 ≤ y i := le_max_right _ _
  have hz (i : Fin a) : 0 ≤ z i := sub_nonneg.mpr (le_max_left _ _)
  have hsum (i : Fin a) : 0 ≤ (y + z) i := add_nonneg (hy i) (hz i)
  have he : y - z = x := sub_sub_cancel _ _
  have hp := (hq v).para y z
  have hm := (q_mix f v).para y z
  rw [he] at hp hm
  rw [(ht.positive hr hf hg hs y hy).2, (ht.positive hr hf hg hs z hz).2,
    (ht.positive hr hf hg hs (y+z) hsum).2] at hp
  linarith

end Reduction

end TensorFrontiers.TR19
