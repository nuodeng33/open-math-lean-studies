module

public import LogRank.ForkFourier
public import LogRank.ForkWalsh

/-! A linear readout of every signed marker on the binary cube
must pay for the edges leaving its low Walsh levels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Matrix Fork

variable {r d : ℕ} {I J : Type} [Fintype I] [Fintype J]

def cubeWeight (x : Fin r → ZMod 2) : ℕ :=
  (univ.filter fun j => x j ≠ 0).card

private theorem step_weight (x : Fin r → ZMod 2) (j : Fin r) :
    cubeWeight (x + Pi.single j 1) ≤ cubeWeight x + 1 := by
  unfold cubeWeight
  refine le_trans (card_le_card ?_) (card_insert_le j _)
  intro i hi
  by_cases he : i = j
  · exact mem_insert.mpr (Or.inl he)
  exact mem_insert.mpr (Or.inr (by simpa [Pi.single_eq_of_ne he] using hi))

private theorem edges (f g : (Fin r → ZMod 2) → ℝ)
    (h : ∀ x j, x j = 0 → f x ≤ g (x + Pi.single j 1)) :
    (∑ x, ((r : ℝ) - cubeWeight x) * f x) ≤ ∑ x, (cubeWeight x : ℝ) * g x := by
  have h₁ (x : Fin r → ZMod 2) :
      ((r : ℝ) - cubeWeight x) * f x = ∑ j, if x j = 0 then f x else 0 := by
    have hc : (univ.filter fun j => x j = 0).card + cubeWeight x = r :=
      (card_filter_add_card_filter_not (fun j => x j = 0)).trans
        (by rw [card_univ,Fintype.card_fin])
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    congr 1
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast hc.symm)
  have h₂ (x : Fin r → ZMod 2) :
      (cubeWeight x : ℝ) * g x = ∑ j, if x j ≠ 0 then g x else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  simp_rw [h₁,h₂]
  rw [sum_comm,sum_comm (s := (univ : Finset (Fin r → ZMod 2)))]
  apply sum_le_sum
  intro j _
  let e : Fin r → ZMod 2 := Pi.single j 1
  rw [← Equiv.sum_comp (Equiv.addRight e) (fun x => if x j ≠ 0 then g x else 0)]
  apply sum_le_sum
  intro x _
  have hi : (x+e) j ≠ 0 ↔ x j = 0 := by
    rw [Pi.add_apply,show e j = 1 by simp [e]]
    exact (by decide : ∀ b : ZMod 2, b+1 ≠ 0 ↔ b = 0) (x j)
  change (if x j = 0 then f x else 0) ≤ if (x+e) j ≠ 0 then g (x+e) else 0
  by_cases hx : x j = 0
  · rw [ite_eq_left hx,ite_eq_left (hi.mpr hx)]
    exact h x j hx
  rw [ite_eq_right hx,ite_eq_right (mt hi.mp hx)]

omit [Fintype J] in
private theorem shift (z : (Fin r → ZMod 2) → I → ℝ)
    (u : (Fin r → ZMod 2) → J → ℝ) (L : Fin r → Matrix J I ℝ)
    (he : ∀ j x, L j *ᵥ z x = (if x j = 0 then (1:ℝ) else -1) • u x)
    (x : Fin r → ZMod 2) (j : Fin r) :
    L j *ᵥ fourier (walsh r) z (x + Pi.single j 1) = fourier (walsh r) u x := by
  funext k
  let e : Fin r → ZMod 2 := Pi.single j 1
  calc
    _ = (Fintype.card (Fin r → ZMod 2) : ℝ)⁻¹ *
        ∑ g, walshChar (x + e) g * (L j *ᵥ z g) k := by
      simp only [fourier,mulVec,dotProduct,Finset.mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro g _
      apply sum_congr rfl
      intro i _
      change L j k i * (_ * (walshChar (x+e) g * z g i)) = _
      ring
    _ = _ := by
      rw [fourier]
      congr 1
      apply sum_congr rfl
      intro g _
      rw [he,Pi.smul_apply,smul_eq_mul,walshChar_mult,walshChar_symm e]
      have hc : walshChar g e = if g j = 0 then (1:ℝ) else -1 := by
        rw [walshChar,show g ⬝ᵥ e = g j from dotProduct_single_one g j]
      rw [hc]
      change _ = walshChar x g * u g k
      split <;> ring

theorem walsh_lower (z : (Fin r → ZMod 2) → I → ℝ)
    (u : (Fin r → ZMod 2) → J → ℝ) (L : Fin r → Matrix J I ℝ)
    {a : ℝ} (ha : 0 ≤ a)
    (hz : ∀ x, z x ⬝ᵥ z x ≤ 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hL : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a * (v ⬝ᵥ v))
    (he : ∀ j x, L j *ᵥ z x = (if x j = 0 then (1:ℝ) else -1) • u x)
    (hd : ∀ x, d < cubeWeight x → fourier (walsh r) u x = 0) :
    (r:ℝ) - d ≤ a * (d+1) := by
  let f := fun x => fourier (walsh r) u x ⬝ᵥ fourier (walsh r) u x
  let g := fun x => fourier (walsh r) z x ⬝ᵥ fourier (walsh r) z x
  let g' := fun x => if cubeWeight x ≤ d+1 then a * g x else 0
  have hf (x) (h : d < cubeWeight x) : f x = 0 := by
    unfold f
    rw [hd x h,zero_dotProduct]
  have hg (x) : 0 ≤ g x := Angle.nn _
  have hs : ∑ x, f x = 1 := by
    unfold f
    rw [parseval]
    simp only [hu,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact inv_mul_cancel₀ (by positivity)
  have ht : ∑ x, g x ≤ 1 := by
    unfold g
    rw [parseval]
    calc
      _ ≤ (Fintype.card (Fin r → ZMod 2) : ℝ)⁻¹ *
          ∑ _ : Fin r → ZMod 2, (1:ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hz x) (by positivity)
      _ = 1 := by
        rw [sum_const,card_univ,nsmul_eq_mul,mul_one]
        exact inv_mul_cancel₀ (by positivity)
  have hb (x : Fin r → ZMod 2) (j : Fin r) (_ : x j = 0) :
      f x ≤ g' (x + Pi.single j 1) := by
    by_cases hx : cubeWeight x ≤ d
    · have hh := hL j (fourier (walsh r) z (x + Pi.single j 1))
      rw [shift z u L he] at hh
      rw [show g' (x + Pi.single j 1) = a * g (x + Pi.single j 1) from
        ite_eq_left ((step_weight x j).trans (Nat.add_le_add_right hx 1))]
      exact hh
    rw [hf x (lt_of_not_ge hx)]
    unfold g'
    exact ite_nonneg (mul_nonneg ha (hg _)) le_rfl
  calc
    _ = ∑ x, ((r:ℝ) - d) * f x := by rw [← Finset.mul_sum,hs,mul_one]
    _ ≤ ∑ x, ((r:ℝ) - cubeWeight x) * f x := by
      apply sum_le_sum
      intro x _
      rcases le_or_gt (cubeWeight x) d with hx|hx
      · exact mul_le_mul_of_nonneg_right
          (sub_le_sub_left (Nat.cast_le.mpr hx) _) (Angle.nn _)
      rw [hf x hx,mul_zero,mul_zero]
    _ ≤ ∑ x, (cubeWeight x : ℝ) * g' x := edges f g' hb
    _ ≤ ∑ x, (a * (d+1)) * g x := by
      apply sum_le_sum
      intro x _
      unfold g'
      split
      next hx =>
        rw [mul_comm a ((d:ℝ)+1),mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx) (mul_nonneg ha (hg _))
      next =>
        rw [mul_zero]
        exact mul_nonneg (by positivity) (hg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (by positivity) ht

end LogRank.Halo
