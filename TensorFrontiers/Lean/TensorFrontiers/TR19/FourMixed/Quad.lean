module

public import TensorFrontiers.TR19.FourMixed
public import TensorFrontiers.TR19.Small.Unbounded

/-! Four orthogonal second-mode zeros reduce the sharp 5 × 6 × 7
slice bound from 27 to 26 along a common first-mode direction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open StructureCompetition.BinaryMode (Vec basis_at finrank_vec orthogonal_image_basis)
open scoped Matrix RealInnerProductSpace

namespace TensorFrontiers.TR19.FourMixed

open Extension Reduction Pencil

variable {k d : ℕ}

/-- Extend an orthonormal family of codimension one, retaining its indices. -/
private theorem extend_frame (u : Fin k → V (k+1)) (hu : ∀ i, vecSq (u i) = 1)
    (ho : ∀ i j, i ≠ j → u i ⬝ᵥ u j = 0) :
    ∃ b : OrthonormalBasis (Fin (k+1)) ℝ (Vec (k+1)), ∀ i : Fin k, (b i.succ).ofLp = u i := by
  let v : Fin k → Vec (k+1) := fun i => WithLp.toLp 2 (u i)
  let F : Fin (k+1) → Vec (k+1) := Fin.cases 0 v
  let s := Set.range (Fin.succ : Fin k → Fin (k+1))
  have hf (i : Fin k) : F i.succ = v i := by simp only [F,Fin.cases_succ]
  have horth : Orthonormal ℝ (s.domRestrict F) := by
    constructor
    · rintro ⟨_,i,rfl⟩
      change ‖F i.succ‖ = 1
      rw [hf]
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [one_pow,← Rigidity.sq_vec]
      exact hu i
    rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩ hij
    have hne : i ≠ j := by
      rintro rfl
      exact hij rfl
    change ⟪F i.succ,F j.succ⟫ = 0
    rw [hf,hf,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
    exact ho i j hne
  obtain ⟨b,hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    ((finrank_vec (k+1)).trans (Fintype.card_fin (k+1)).symm)
  refine ⟨b,fun i => ?_⟩
  rw [hb i.succ ⟨i,rfl⟩,hf]

/-- Each member of a deficient orthonormal family contributes a unit loss. -/
theorem frame_defects (n : Fin d → ℕ) (hn : ∀ i, 0 < n i) {T : Tensor (prepend (k+1) n)}
    (hT : spectral (prepend (k+1) n) T ≤ 1) {C : ℝ}
    (hcap : ∀ S : Tensor n, spectral n S ≤ 1 → frobSq n S ≤ C)
    (u : Fin k → V (k+1)) (hu : ∀ i, vecSq (u i) = 1) (ho : ∀ i j, i ≠ j → u i ⬝ᵥ u j = 0)
    (hl : ∀ i, frobSq n (peel n T (u i)) ≤ C - 1) :
    frobSq (prepend (k+1) n) T ≤ C + k * (C - 1) := by
  obtain ⟨b,hb⟩ := extend_frame u hu ho
  rw [peel_frame n T b,Fin.sum_univ_succ]
  simp_rw [hb]
  have h := hcap _ (peel_ball n (Nat.succ_pos k) hn hT (x := (b 0).ofLp)
    (by rw [Rigidity.sq_vec,b.orthonormal.1,one_pow]))
  refine add_le_add h ?_
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  rwa [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum

/-- The first vector is common to all four orthogonal zeros. -/
def QuadZero : Prop :=
  ∀ T : Tensor ![5,5,6,7],
    ∃ (x : V 5) (y : Fin 4 → V 5) (z : Fin 4 → V 6),
      x ≠ 0 ∧ (∀ i, y i ≠ 0) ∧ (∀ i, z i ≠ 0) ∧
      (∀ i j, i ≠ j → y i ⬝ᵥ y j = 0) ∧ (∀ i, output T x (y i) (z i) = 0)

private theorem cap_567 (T : Tensor ![5,6,7]) (ht : spectral ![5,6,7] T ≤ 1) :
    frobSq ![5,6,7] T ≤ 27 := by
  have he : tau ![5,6,7] = 1 / Real.sqrt 27 := by
    rw [Small.exact_xor (by decide) (by decide) (by decide) (by decide),
      show Small.score 5 6 7 = 27 by decide +kernel]
    norm_num
  have h := ((tau_isGreatest ![5,6,7] (by decide)).1 T).trans ht
  rw [he,one_div,inv_mul_le_iff₀ (Real.sqrt_pos.mpr (by norm_num)),mul_one] at h
  exact (Real.sqrt_le_sqrt_iff (by norm_num : (0 : ℝ) ≤ 27)).mp h

theorem quad_upper (h : QuadZero) (T : Tensor ![5,5,6,7]) (ht : spectral ![5,5,6,7] T ≤ 1) :
    frobSq ![5,5,6,7] T ≤ 134 := by
  obtain ⟨x,y,z,hx,hy,hz,ho,he⟩ := h T
  obtain ⟨r,x',hr,hx',rfl⟩ := unit_scale x hx
  choose s u hs hu hsu using fun i => unit_scale (y i) (hy i)
  choose t v hv' hv htv using fun i => unit_scale (z i) (hz i)
  have ho' (i j : Fin 4) (hij : i ≠ j) : u i ⬝ᵥ u j = 0 := by
    have h := ho i j hij
    rw [hsu i,hsu j,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hs i).ne')).resolve_left (hs j).ne'
  have he' (i : Fin 4) : output T x' (u i) (v i) = 0 := by
    have h := he i
    rw [hsu i,htv i,out_x,out_y,out_z] at h
    simpa only [smul_eq_zero,hr.ne',(hs i).ne',(hv' i).ne',false_or] using h
  have hm : ∀ i, 0 < ![6,7] i := by decide
  have hl : ∀ i, 0 < ![5,6,7] i := by decide
  have hn := unary_pos (by decide : 0 < 7)
  have cap : ∀ S : Tensor ![6,7], spectral ![6,7] S ≤ 1 → frobSq ![6,7] S ≤ 6 := by
    simpa only [mul_one,Nat.cast_ofNat] using prepend_cap ![7] (by decide : 0 < 6) hn
      (unary_bound (by decide : 0 < 7))
  have h₁ := peel_ball ![5,6,7] (by decide) hl ht hx'
  have hd (i : Fin 4) :
      frobSq ![6,7] (peel ![6,7] (peel ![5,6,7] T x') (u i)) ≤ 6 - 1 := by
    have h₂ := peel_ball ![6,7] (by decide) hm h₁ (hu i)
    have h₃ := one_defect ![7] (by decide) hn h₂ (unary_bound (by decide : 0 < 7)) (hv i)
      (by rw [output_zero (he' i)]; simp [frobSq])
    simpa only [mul_one,Nat.cast_ofNat] using h₃
  have hframe := frame_defects ![6,7] hm h₁ cap u hu ho' hd
  have htotal := one_defect ![5,6,7] (by decide) hl ht cap_567 hx' (by
    norm_num at hframe ⊢
    exact hframe)
  norm_num at htotal
  exact htotal

theorem quad_exact (h : QuadZero) : tau ![5,5,6,7] = 1 / Real.sqrt 134 := by
  have hn : ∀ i, 0 < ![5,5,6,7] i := by decide
  have hu : ∀ i, ![5,5,6,7] i ≤ 8 := by decide
  apply (normalize_bound hn (by norm_num : (0 : ℝ) < 134) (quad_upper h)).2.mpr
  obtain ⟨T,hT,hS⟩ := Xor.available _ hn hu
  refine ⟨T,hS,hT.trans ?_⟩
  rw [show Xor.counts 4 ![5,5,6,7] 0 = 134 by decide +kernel]
  norm_num

end TensorFrontiers.TR19.FourMixed
