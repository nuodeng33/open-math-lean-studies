module
public import DropUnion.NormPrefixProdRank
public import Mathlib.LinearAlgebra.Matrix.PosDef
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

def coeffColumns {r:ℕ} (G : Fin r → E32) : Matrix (Fin 33) (Fin r) ℝ :=
  fun i j=>G j i

def coeffGram {r:ℕ} (G : Fin r → E32) : Matrix (Fin r) (Fin r) ℝ :=
  (coeffColumns G)ᵀ * coeffColumns G

def gramAnnMatrix {r:ℕ} (G : Fin r → E32) : Matrix (Fin 33) (Fin 33) ℝ :=
  1-coeffColumns G*(coeffGram G)⁻¹*(coeffColumns G)ᵀ

def gramAnn {r:ℕ} (G : Fin r → E32) : E32 →ₗ[ℝ] E32 :=
  matVec33Lin (gramAnnMatrix G)

lemma coeffColumns_mulVec {r:ℕ} (G : Fin r → E32) (c : Fin r→ℝ) :
    coeffColumns G *ᵥ c=∑ j : Fin r,c j • G j := by
  ext i; simp [coeffColumns,Matrix.mulVec,dotProduct,mul_comm]

lemma coeffGram_det_ne {r:ℕ} {G : Fin r→E32} (hG : LinearIndependent ℝ G) :
    (coeffGram G).det≠0 := by
  have hcols : Function.Injective (coeffColumns G).mulVec :=
    Matrix.mulVec_injective_iff.mpr hG
  have hk : LinearMap.ker (coeffColumns G).mulVecLin=⊥ :=
    LinearMap.ker_eq_bot.mpr hcols
  have hkg : LinearMap.ker (coeffGram G).mulVecLin=⊥ := by
    rw [coeffGram,Matrix.ker_mulVecLin_transpose_mul_self,hk]
  have hi : Function.Injective (coeffGram G).mulVec :=
    LinearMap.ker_eq_bot.mp hkg
  have hunit : IsUnit (coeffGram G) := Matrix.mulVec_injective_iff_isUnit.mp hi
  exact isUnit_iff_ne_zero.mp ((coeffGram G).isUnit_iff_isUnit_det.mp hunit)

theorem gramAnn_ker_iff {r:ℕ} {G : Fin r→E32} (hG : LinearIndependent ℝ G) (x:E32) :
    gramAnn G x=0 ↔ x∈Submodule.span ℝ (Set.range G) := by
  have hd := coeffGram_det_ne hG
  have hg : (coeffGram G)⁻¹*coeffGram G=1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)
  have heq : gramAnn G x = x-coeffColumns G *ᵥ ((coeffGram G)⁻¹ *ᵥ ((coeffColumns G)ᵀ *ᵥ x)) := by
    change ((1-coeffColumns G*(coeffGram G)⁻¹*(coeffColumns G)ᵀ : Matrix _ _ ℝ) *ᵥ x)=_
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec]
  rw [heq]
  constructor
  · intro h
    have hEq := sub_eq_zero.mp h
    rw [hEq,coeffColumns_mulVec]
    exact Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  · intro hx
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
    rw [←coeffColumns_mulVec] at hc
    have hgram : (coeffColumns G)ᵀ *ᵥ (coeffColumns G *ᵥ c)=coeffGram G *ᵥ c := by
      rw [Matrix.mulVec_mulVec]; rfl
    have hinv : (coeffGram G)⁻¹ *ᵥ (coeffGram G *ᵥ c)=c := by
      rw [Matrix.mulVec_mulVec,hg,Matrix.one_mulVec]
    rw [←hc,hgram,hinv,sub_self]

theorem continuous_coeffColumns {r:ℕ} : Continuous (coeffColumns (r:=r)) :=
  continuous_matrix fun i j=>(continuous_apply i).comp (continuous_apply j)

theorem continuous_coeffGram {r:ℕ} : Continuous (coeffGram (r:=r)) :=
  (continuous_coeffColumns.matrix_transpose).matrix_mul continuous_coeffColumns

theorem gramAnnMatrix_continuousAt {r:ℕ} {G : Fin r→E32} (hG : LinearIndependent ℝ G) :
    ContinuousAt gramAnnMatrix G := by
  have hI : ContinuousAt (fun H : Fin r→E32=>(coeffGram H)⁻¹) G := by
    apply ContinuousAt.comp (continuousAt_matrix_inv _ ?_) continuous_coeffGram.continuousAt
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (coeffGram_det_ne hG)
  have hm1 : Continuous (fun z : Matrix (Fin 33) (Fin r) ℝ × Matrix (Fin r) (Fin r) ℝ => z.1*z.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hm2 : Continuous (fun z : Matrix (Fin 33) (Fin r) ℝ × Matrix (Fin r) (Fin 33) ℝ => z.1*z.2) :=
    continuous_fst.matrix_mul continuous_snd
  have hA : ContinuousAt (fun H : Fin r→E32=>coeffColumns H*(coeffGram H)⁻¹) G :=
    hm1.continuousAt.comp (continuous_coeffColumns.continuousAt.prodMk hI)
  have hB : ContinuousAt (fun H : Fin r→E32=>coeffColumns H*(coeffGram H)⁻¹*(coeffColumns H)ᵀ) G :=
    hm2.continuousAt.comp (hA.prodMk continuous_coeffColumns.matrix_transpose.continuousAt)
  exact continuousAt_const.sub hB

/-- Uniform continuous annihilator along an actual rank-stable family once its 17 (or general r)
independent vectors are selected. Every column converges and the kernel is exactly the span,
not a weaker external annihilator hypothesis. -/
theorem moving_gram_annihilator {r:ℕ} {α:Type*} {f:Filter α} {G0 : Fin r→E32}
    (h0 : LinearIndependent ℝ G0) {G : α→Fin r→E32} (hG : Tendsto G f (𝓝 G0))
    (hGi : ∀ᶠ t in f, LinearIndependent ℝ (G t)) :
    (∀ k:Fin 33,Tendsto (fun t=>gramAnn (G t) (ebasis k)) f (𝓝 (gramAnn G0 (ebasis k)))) ∧
      (∀ᶠ t in f,∀ x,gramAnn (G t) x=0 ↔ x∈Submodule.span ℝ (Set.range (G t))) ∧
      ∀ x,gramAnn G0 x=0 ↔ x∈Submodule.span ℝ (Set.range G0) := by
  refine ⟨?_,hGi.mono fun t ht x=>gramAnn_ker_iff ht x,gramAnn_ker_iff h0⟩
  intro k
  have hAnn := (gramAnnMatrix_continuousAt h0).tendsto.comp hG
  have hmat : Continuous (fun A : Mat33=>matVec33 A (ebasis k)) := by
    open StructureCompetition.SemiGeometry StructureCompetition.RealProjection in
    exact (pmap_continuous pmap_matVec33).comp (continuous_id.prodMk continuous_const)
  exact hmat.continuousAt.tendsto.comp hAnn

#print axioms gramAnn_ker_iff
#print axioms moving_gram_annihilator
end
end MultiplicationBudget.DropUnion
