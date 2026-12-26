module

public import TensorFrontiers.TR19.FourMixed
public import TensorFrontiers.TR19.Small.Unbounded

/-! Two orthogonal kernel directions in the same slice produce a second
loss. Only the second-mode vectors need to be orthogonal. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open StructureCompetition.BinaryMode (Vec basis_at finrank_vec orthogonal_image_basis)
open scoped Matrix RealInnerProductSpace

namespace TensorFrontiers.TR19.FourMixed

open Extension Reduction Pencil

variable {c d : ℕ}

/-- Given the trilinear output of a four-mode tensor, seek orthogonal
zeros in its second argument while fixing the first argument. -/
def TwinZero (c : ℕ) : Prop :=
  ∀ T : Tensor ![3,3,c,c+1],
    ∃ (x y : V 3) (z : V c) (u : V 3) (v : V c),
      x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ y ⬝ᵥ u = 0 ∧
      output T x y z = 0 ∧ output T x u v = 0

private theorem norm_one {u : V 3} (hu : vecSq u = 1) :
    ‖(WithLp.toLp 2 u : Vec 3)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow,← Rigidity.sq_vec]
  exact hu

private theorem pair_basis {u v : V 3} (hu : vecSq u = 1) (hv : vecSq v = 1) (ho : u ⬝ᵥ v = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (Vec 3), (b 0).ofLp = u ∧ (b 1).ofLp = v := by
  let x : Vec 3 := WithLp.toLp 2 u
  let y : Vec 3 := WithLp.toLp 2 v
  have hxy : ⟪x,y⟫ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
    exact ho
  let F : Fin 3 → Vec 3 := ![x,y,0]
  have horth : Orthonormal ℝ (({0,1} : Set (Fin 3)).domRestrict F) := by
    constructor
    · rintro ⟨i,hi⟩
      rcases (show i = 0 ∨ i = 1 from hi) with rfl | rfl
      · exact norm_one hu
      exact norm_one hv
    rintro ⟨i,hi⟩ ⟨j,hj⟩ hij
    rcases (show i = 0 ∨ i = 1 from hi) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 from hj) with rfl | rfl
    · exact (hij rfl).elim
    · exact hxy
    · exact (real_inner_comm x y).trans hxy
    exact (hij rfl).elim
  obtain ⟨b,hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    ((finrank_vec 3).trans (Fintype.card_fin 3).symm)
  refine ⟨b,?_,?_⟩
  · rw [hb 0 (by simp)]
    rfl
  rw [hb 1 (by simp)]
  rfl

theorem two_defects (n : Fin d → ℕ) (hn : ∀ i, 0 < n i) {T : Tensor (prepend 3 n)}
    (hT : spectral (prepend 3 n) T ≤ 1) {C : ℝ}
    (hcap : ∀ S : Tensor n, spectral n S ≤ 1 → frobSq n S ≤ C)
    {u v : V 3} (hu : vecSq u = 1) (hv : vecSq v = 1) (ho : u ⬝ᵥ v = 0)
    (hl : frobSq n (peel n T u) ≤ C - 1) (hr : frobSq n (peel n T v) ≤ C - 1) :
    frobSq (prepend 3 n) T ≤ 3 * C - 2 := by
  obtain ⟨b,hb,hb'⟩ := pair_basis hu hv ho
  rw [peel_frame n T b, Fin.sum_univ_three,hb,hb']
  have h := hcap _ (peel_ball n (by decide) hn hT (x := (b 2).ofLp)
    (by rw [Rigidity.sq_vec,b.orthonormal.1,one_pow]))
  linarith only [hl,hr,h]

private theorem square_cap {m : Fin d → ℕ} (hm : ∀ i, 0 < m i)
    {C : ℝ} (hc : 0 < C) (he : tau m = 1 / Real.sqrt C)
    (T : Tensor m) (ht : spectral m T ≤ 1) : frobSq m T ≤ C := by
  have h := ((tau_isGreatest _ hm).1 T).trans ht
  rw [he,one_div,inv_mul_le_iff₀ (Real.sqrt_pos.mpr hc),mul_one] at h
  exact (Real.sqrt_le_sqrt_iff hc.le).mp h

private theorem tail_cap (hc : c = 5 ∨ c = 6)
    (T : Tensor ![3,c,c+1]) (ht : spectral ![3,c,c+1] T ≤ 1) :
    frobSq ![3,c,c+1] T ≤ 3 * (c : ℝ) - 1 := by
  have hpos : 0 < c := by omega
  have he := Small.exact_four (a := 3) (b := c) (c := c+1) (by decide) (by omega)
    (by omega) (by decide)
  refine square_cap (Small.dims_pos (by decide) hpos (Nat.succ_pos c)) ?_ ?_ T ht
  · rcases hc with rfl | rfl <;> norm_num
  rcases hc with rfl | rfl
  · rw [he, show Small.score 3 5 (5+1) = 14 by decide +kernel]
    norm_num
  rw [he, show Small.score 3 6 (6+1) = 17 by decide +kernel]
  norm_num


/-- A pair of orthogonal second-mode zeros gives a loss of two within a
single leading slice. Each ordinary leading slice already loses one. -/
theorem paired_upper (hc : c = 5 ∨ c = 6) (h : TwinZero c)
    (T : Tensor ![3,3,c,c+1]) (ht : spectral ![3,3,c,c+1] T ≤ 1) :
    frobSq ![3,3,c,c+1] T ≤ 3 * (3 * (c : ℝ) - 1) - 1 := by
  have hp : 0 < c := by omega
  have hn := unary_pos (Nat.succ_pos c)
  have hm : ∀ i, 0 < ![c,c+1] i := prepend_pos hp hn
  have hl : ∀ i, 0 < ![3,c,c+1] i := prepend_pos (by decide : 0 < 3) hm
  have cap : ∀ S : Tensor ![c,c+1], spectral ![c,c+1] S ≤ 1 → frobSq ![c,c+1] S ≤ (c : ℝ) := by
    simpa only [mul_one] using prepend_cap ![c+1] hp hn (unary_bound (Nat.succ_pos c))
  obtain ⟨x,y,z,u,v,hx,hy,hz,hu,hv,ho,he,hf⟩ := h T
  obtain ⟨r,x',hr,hx',rfl⟩ := unit_scale x hx
  obtain ⟨s,y',hs,hy',rfl⟩ := unit_scale y hy
  obtain ⟨t,z',ht',hz',rfl⟩ := unit_scale z hz
  obtain ⟨w,u',hw,hu',rfl⟩ := unit_scale u hu
  obtain ⟨q,v',hq,hv',rfl⟩ := unit_scale v hv
  have ho' : y' ⬝ᵥ u' = 0 := by
    simpa only [smul_dotProduct,dotProduct_smul,smul_eq_mul,mul_eq_zero,
      hs.ne',hw.ne',false_or] using ho
  have he' : output T x' y' z' = 0 := by
    simpa only [out_x,out_y,out_z,smul_eq_zero,hr.ne',hs.ne',ht'.ne',false_or] using he
  have hf' : output T x' u' v' = 0 := by
    simpa only [out_x,out_y,out_z,smul_eq_zero,hr.ne',hw.ne',hq.ne',false_or] using hf
  have h₁ := peel_ball ![3,c,c+1] (by decide) hl ht hx'
  have defect (m : V 3) (n : V c) (hm' : vecSq m = 1) (hn' : vecSq n = 1)
      (hz' : output T x' m n = 0) :
      frobSq ![c,c+1] (peel ![c,c+1] (peel ![3,c,c+1] T x') m) ≤ (c : ℝ) - 1 := by
    have h₂ := peel_ball ![c,c+1] (by decide) hm h₁ hm'
    have h₃ := one_defect ![c+1] hp hn h₂ (unary_bound (Nat.succ_pos c)) hn'
      (by rw [output_zero hz']; simp [frobSq])
    rwa [mul_one] at h₃
  have hd := two_defects ![c,c+1] hm h₁ cap hy' hu' ho'
    (defect y' z' hy' hz' he') (defect u' v' hu' hv' hf')
  have htotal := one_defect ![3,c,c+1] (by decide) hl ht (tail_cap hc) hx'
    (by linarith only [hd])
  simpa only [Nat.cast_ofNat] using htotal

theorem paired_exact (hc : c = 5 ∨ c = 6) (h : TwinZero c) :
    tau ![3,3,c,c+1] = 1 / Real.sqrt (3 * (3 * (c : ℝ) - 1) - 1) := by
  have hn : ∀ i, 0 < ![3,3,c,c+1] i := by rcases hc with rfl | rfl <;> decide
  have hu : ∀ i, ![3,3,c,c+1] i ≤ 8 := by rcases hc with rfl | rfl <;> decide
  have hpos : 0 < 3 * (3 * (c : ℝ) - 1) - 1 := by rcases hc with rfl | rfl <;> norm_num
  apply (normalize_bound hn hpos (paired_upper hc h)).2.mpr
  obtain ⟨T,hT,hS⟩ := Xor.available _ hn hu
  refine ⟨T,hS,hT.trans ?_⟩
  rcases hc with rfl | rfl
  · rw [show Xor.counts 4 ![3,3,5,5+1] 0 = 41 by decide +kernel]
    norm_num
  rw [show Xor.counts 4 ![3,3,6,6+1] 0 = 50 by decide +kernel]
  norm_num
end TensorFrontiers.TR19.FourMixed
