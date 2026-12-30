module

public import LogRank.HaloCubeEntropy

/-! The same sharp entropy cost holds under coordinate-dependent mean square errors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Matrix Real

variable {r : ℕ} {I J : Type} [Fintype I] [Fintype J]

def readError (z : (Fin r → Bool) → I → ℝ) (u : (Fin r → Bool) → J → ℝ)
    (L : Fin r → Matrix J I ℝ) (j : Fin r) (x : Fin r → Bool) : ℝ :=
  let v := L j *ᵥ z x - bitSign x j • u x
  v ⬝ᵥ v

theorem gain_floor (z : (Fin r → Bool) → I → ℝ) (u : (Fin r → Bool) → J → ℝ)
    (L : Fin r → Matrix J I ℝ) (hu : ∀ x, u x ⬝ᵥ u x = 1) (j : Fin r)
    {e : ℝ} (he : 0 ≤ e)
    (h : (∑ x, readError z u L j x) ≤ (Fintype.card (Fin r → Bool):ℝ) * e^2) :
    1 - e ≤ gain z u L j := by
  let n : ℝ := Fintype.card (Fin r → Bool)
  let f (x : Fin r → Bool) := bitSign x j * (u x ⬝ᵥ L j *ᵥ z x) - 1
  have hn : 0 < n := by unfold n; positivity
  have hh (x : Fin r → Bool) : f x ^ 2 ≤ readError z u L j x := by
    let v := bitSign x j • u x
    have hv : v ⬝ᵥ v = 1 := by
      dsimp only [v]
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        hu, mul_one, ← sq, bitSign_sq]
    have hg : f x = v ⬝ᵥ (L j *ᵥ z x - v) := by
      rw [dotProduct_sub, hv]
      simp only [f, v, smul_dotProduct, smul_eq_mul]
    rw [hg]
    have ht := Angle.cs v (L j *ᵥ z x - v)
    rw [hv, one_mul] at ht
    exact ht
  have hq : (∑ x, f x)^2 ≤ n * ∑ x, f x ^ 2 := by
    simpa only [dotProduct, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one, sq, n] using
      Angle.cs (fun _ : Fin r → Bool => 1) f
  have hs : (∑ x, f x)^2 ≤ (n*e)^2 := by
    apply hq.trans
    rw [mul_pow, sq n, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((sum_le_sum (s := univ) fun x _ => hh x).trans h) hn.le
  have hu' : -(n*e) ≤ ∑ x, f x :=
    (abs_le.mp (le_of_sq_le_sq ((sq_abs _).le.trans hs) (mul_nonneg hn.le he))).1
  simp only [f, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one] at hu'
  rw [gain, le_inv_mul_iff₀ hn]
  unfold n at *
  linarith only [hu']

theorem cube_floor (z : (Fin r → Bool) → I → ℝ) (u : (Fin r → Bool) → J → ℝ)
    (L : Fin r → Matrix J I ℝ) (a b : Fin r → ℝ) (ha : ∀ j, 0 < a j)
    (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a j * (v ⬝ᵥ v))
    (hb : ∀ j, 0 ≤ b j ∧ b j ≤ gain z u L j) :
    (∑ j, binaryPrice (b j / √(a j))) ≤
      log (2 * (min (Fintype.card I) (Fintype.card J):ℝ)) ∧
    (∑ j, b j ^ 2 / a j) ≤ 2 * log (2 * (min (Fintype.card I) (Fintype.card J):ℝ)) := by
  let c (j : Fin r) := b j / gain z u L j
  let M (j : Fin r) := c j • L j
  have hc (j : Fin r) : 0 ≤ c j ∧ c j ≤ 1 ∧ c j * gain z u L j = b j := by
    rcases (hb j).1.trans (hb j).2 |>.eq_or_lt with he | he
    · have hz' := le_antisymm ((hb j).2.trans_eq he.symm) (hb j).1
      simp [c, hz']
    exact ⟨div_nonneg (hb j).1 he.le, (div_le_one he).mpr (hb j).2,
      div_mul_cancel₀ _ he.ne'⟩
  have hm (j : Fin r) (v : I → ℝ) :
      (M j *ᵥ v) ⬝ᵥ (M j *ᵥ v) ≤ a j * (v ⬝ᵥ v) := by
    dsimp only [M]
    rw [smul_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq]
    exact (mul_le_of_le_one_left (Angle.nn _) (pow_le_one₀ (hc j).1 (hc j).2.1)).trans
      (hl j v)
  have hg (j : Fin r) : gain z u M j = b j := by
    apply Eq.trans _ (hc j).2.2
    simp only [M, gain, smul_mulVec, dotProduct_smul, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun _ _ => ?_
    ring
  simpa only [hg] using And.intro (cube_entropy z u M a ha hz hu hm)
    (cube_energy z u M a ha hz hu hm)

theorem cube_noisy (z : (Fin r → Bool) → I → ℝ) (u : (Fin r → Bool) → J → ℝ)
    (L : Fin r → Matrix J I ℝ) (a e : Fin r → ℝ) (ha : ∀ j, 0 < a j)
    (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a j * (v ⬝ᵥ v))
    (he : ∀ j, 0 ≤ e j ∧ e j ≤ 1)
    (herr : ∀ j, (∑ x, readError z u L j x) ≤
      (Fintype.card (Fin r → Bool):ℝ) * (e j)^2) :
    (∑ j, binaryPrice ((1-e j) / √(a j))) ≤
      log (2 * (min (Fintype.card I) (Fintype.card J):ℝ)) ∧
    (∑ j, (1-e j)^2 / a j) ≤ 2 * log (2 * (min (Fintype.card I) (Fintype.card J):ℝ)) :=
  cube_floor z u L a (fun j => 1-e j) ha hz hu hl fun j =>
    ⟨sub_nonneg.mpr (he j).2, gain_floor z u L hu j (he j).1 (herr j)⟩

end LogRank.Halo
