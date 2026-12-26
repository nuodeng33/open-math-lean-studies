module

public import TensorFrontiers.TR19.FourMixed.Zero
public import TensorFrontiers.TR19.Xor.Witness

/-! A parity loss for four real modes and two cases of equality. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open StructureCompetition.BinaryMode (Vec basis_at finrank_vec orthogonal_image_basis)
open scoped Matrix RealInnerProductSpace

namespace TensorFrontiers.TR19.FourMixed

open Extension Reduction Pencil

variable {a b c p d : ℕ}

theorem prepend_cap (n : Fin d → ℕ) (ha : 0 < a) (hn : ∀ i, 0 < n i)
    {C : ℝ} (hcap : ∀ S : Tensor n, spectral n S ≤ 1 → frobSq n S ≤ C)
    (T : Tensor (prepend a n)) (ht : spectral (prepend a n) T ≤ 1) :
    frobSq (prepend a n) T ≤ a * C := by
  rw [frobSq_slice]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => hcap _ ((slice_le a n ha hn T i).trans ht))
  rwa [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h

/-- A deficient unit direction in every first-mode plane costs at least
one unit of mass in each singular slice except possibly the largest. -/
theorem upper (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : p = b + c - 1)
    (h : parity b c p = true) (T : Tensor ![a,b,c,p]) (ht : spectral ![a,b,c,p] T ≤ 1) :
    frobSq ![a,b,c,p] T ≤ a * ((b : ℝ) * c - 1) + 1 := by
  have hp' : 0 < p := by omega
  have hn := unary_pos hp'
  have hm : ∀ i, 0 < ![c,p] i := prepend_pos hc hn
  have hl : ∀ i, 0 < ![b,c,p] i := prepend_pos hb hm
  have cap : ∀ S : Tensor ![c,p], spectral ![c,p] S ≤ 1 → frobSq ![c,p] S ≤ (c : ℝ) := by
    simpa only [mul_one] using prepend_cap ![p] hc hn (unary_bound hp')
  apply plane_defect ![b,c,p] ha hl ht (prepend_cap ![c,p] hb hm cap)
  intro u v hu hv huv
  obtain ⟨x,y,z,hx,hy,hz,he⟩ := plane_zero hb hc hp h T u v
  refine ⟨x,hx,?_⟩
  have h₁ := peel_ball ![b,c,p] ha hl ht (plane_unit hu hv huv hx)
  apply one_defect ![c,p] hb hm h₁ cap hy
  have h₂ := peel_ball ![c,p] hb hm h₁ hy
  have h₃ := one_defect ![p] hc hn h₂ (unary_bound hp') hz (by rw [he]; simp [frobSq])
  rwa [mul_one] at h₃

/-- Test equality using a signed octonion tensor. -/
theorem exact_of_count (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hp : p = b + c - 1)
    (h : parity b c p = true) (hs : ∀ i, ![a,b,c,p] i ≤ 8)
    (he : Xor.counts 4 ![a,b,c,p] 0 = a * (b * c - 1) + 1) :
    tau ![a,b,c,p] = 1 / Real.sqrt (a * ((b : ℝ) * c - 1) + 1) := by
  have hn : ∀ i, 0 < ![a,b,c,p] i := prepend_pos ha
    (prepend_pos hb (prepend_pos hc (unary_pos (show 0 < p by omega))))
  have hi : 1 ≤ b * c := Nat.mul_pos hb hc
  have hw : (Xor.counts 4 ![a,b,c,p] 0 : ℝ) = a * ((b : ℝ) * c - 1) + 1 := by
    rw [he,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hi,Nat.cast_one,Nat.cast_mul]
  have hpos : 0 < (a : ℝ) * (b * (c : ℝ) - 1) + 1 := by
    rw [← hw,he]
    positivity
  apply (normalize_bound hn hpos (upper ha hb hc hp h)).2.mpr
  obtain ⟨T,hT,hS⟩ := Xor.available _ hn hs
  exact ⟨T,hS,hT.trans hw⟩

private theorem parity_357 : parity 3 5 7 = true := by decide +kernel

theorem two : tau ![2,3,5,7] = 1 / Real.sqrt 29 := by
  have h := exact_of_count (by decide : 0 < 2) (by decide) (by decide) rfl
    parity_357 (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

theorem three : tau ![3,3,5,7] = 1 / Real.sqrt 43 := by
  have h := exact_of_count (by decide : 0 < 3) (by decide) (by decide) rfl
    parity_357 (by decide +kernel) (by decide +kernel)
  norm_num at h ⊢
  exact h

end TensorFrontiers.TR19.FourMixed
