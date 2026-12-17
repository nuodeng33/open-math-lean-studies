module

public import O5Canonical
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! Isometric real/complex table realization and its genuine finite-dimensional
orthogonal projection. No spectral or group assumption is needed for the
generic projection identity. -/
open scoped InnerProductSpace
open Set Finset Submodule MAIS.SelectionNonzeroLimit MAIS.SelectionSupport
namespace MAIS.O5Regular
noncomputable section
variable {G : Type} [Fintype G]
abbrev ComplexTable (G : Type) := G → G → G → ℂ
abbrev TableSpace (G : Type) [Fintype G] := EuclideanSpace ℂ (G × G × G)

def scale (G : Type) [Fintype G] : ℝ :=
  Real.sqrt ((Fintype.card G : ℝ)^3)

def table (u : ComplexTable G) : TableSpace G :=
  WithLp.toLp ((2 : ℕ) : ENNReal) fun (x : G × G × G) => u x.1 x.2.1 x.2.2 / (scale G : ℂ)

theorem scale_sq : (scale G : ℂ)^2 = (Fintype.card G : ℂ)^3 := by
  unfold scale
  exact_mod_cast (Real.sq_sqrt (by positivity : 0 ≤ (Fintype.card G : ℝ)^3))

theorem table_inner (u v : ComplexTable G) :
    ⟪table u, table v⟫_ℂ =
      (∑ a, ∑ b, ∑ c, star (u a b c) * v a b c) / (Fintype.card G : ℂ)^3 := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  simp_rw [RCLike.inner_apply']
  change ∑ a, ∑ b, ∑ c,
    star (u a b c / (scale G : ℂ)) * (v a b c / (scale G : ℂ)) = _
  simp_rw [star_div₀,Complex.star_def,Complex.conj_ofReal,div_mul_div_comm,← pow_two,scale_sq,Finset.sum_div]

def asComplex (v : LogitTable G) : ComplexTable G := fun a b c => v a b c

theorem table_norm (v : LogitTable G) : ‖table (asComplex v)‖ = logitNorm v := by
  rw [@norm_eq_sqrt_re_inner ℂ,table_inner,logitNorm]
  congr 1
  have h :
      (∑ a, ∑ b, ∑ c, star (asComplex v a b c) * asComplex v a b c : ℂ) /
        (Fintype.card G : ℂ)^3 =
      ((∑ a, ∑ b, ∑ c, (v a b c)^2) / (Fintype.card G : ℝ)^3 : ℝ) := by
    push_cast
    simp [asComplex,pow_two]
  rw [h]
  rfl

variable [Group G]
def tensor (χ : G → ℂ) : TableSpace G :=
  table fun a b c => χ (a*b*c⁻¹)

theorem tensor_inner_normalized (v : LogitTable G) (χ : G → ℂ) :
    ⟪tensor χ, table (asComplex (MAIS.SelectionNonzeroLimit.normalize v))⟫_ℂ =
      characterPairing v χ / (logitNorm v : ℂ) := by
  rw [tensor,table_inner,characterPairing]
  simp only [asComplex,MAIS.SelectionNonzeroLimit.normalize,Complex.ofReal_div, ← mul_div_assoc,← Finset.sum_div]
  rw [div_right_comm]
  congr 2
  simp [mul_comm]

theorem tensor_inner (χ ψ : G → ℂ) :
    ⟪tensor χ, tensor ψ⟫_ℂ =
      (Fintype.card G : ℂ)⁻¹ * ∑ g, star (χ g) * ψ g := by
  rw [tensor,tensor,table_inner]
  have h (a b : G) : (∑ c, star (χ (a*b*c⁻¹)) * ψ (a*b*c⁻¹)) =
      ∑ g, star (χ g) * ψ g :=
    Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft (a*b))) _ _ fun _ => rfl
  have hg : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  field_simp

section Projection
variable {J K : Type*} [Fintype J] [DecidableEq K]
variable (χ : J → G → ℂ) (labels : J → K)

def positions (k : K) : Finset J := Finset.univ.filter fun j => labels j = k

def classSpan (k : K) : Submodule ℂ (TableSpace G) := by
  classical
  exact Submodule.span ℂ ((positions labels k).image (tensor ∘ χ) : Set (TableSpace G))

theorem projection_identity (h : Orthonormal ℂ (tensor ∘ χ)) (v : LogitTable G) (k : K) :
    ‖(classSpan χ labels k).orthogonalProjection (table (asComplex (normalize v)))‖ =
      spectralWeight labels χ v k := by
  classical
  let S := classSpan χ labels k
  let x := table (asComplex (normalize v))
  let b : OrthonormalBasis (positions labels k) ℂ S :=
    OrthonormalBasis.span h (positions labels k)
  change ‖S.orthogonalProjection x‖ = _
  have H := b.sum_sq_norm_inner_right (S.orthogonalProjection x)
  simp only [inner_orthogonalProjection_eq_of_mem_left] at H
  have Hb (i : positions labels k) :
      (b i : TableSpace G) = tensor (χ i) :=
    OrthonormalBasis.span_apply h _ i
  simp_rw [Hb,x,tensor_inner_normalized] at H
  have hq : (∑ i : (positions labels k), (‖characterPairing v (χ i)‖ / logitNorm v)^2) =
      ‖S.orthogonalProjection x‖^2 := by
    simpa only [norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),logitNorm] using H
  change _ = Real.sqrt (∑ i ∈ positions labels k, (‖characterPairing v (χ i)‖ / logitNorm v)^2)
  rw [← Finset.sum_attach (positions labels k)
    (fun i => (‖characterPairing v (χ i)‖ / logitNorm v)^2)]
  change _ = Real.sqrt (∑ i : positions labels k, (‖characterPairing v (χ i)‖ / logitNorm v)^2)
  rw [hq,Real.sqrt_sq (norm_nonneg _)]

end Projection
end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.table_norm
#print axioms MAIS.O5Regular.projection_identity
