import ParitySingleSpectrum
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! An explicitly diagonalizing real chart for the separated spectrum.
The expansion conorm is the actual largest root r; the other two
eigendirections and the fixed line have sup operator norm at most one. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Matrix Set Filter MeasureTheory
open scoped Matrix Topology
set_option maxRecDepth 4096

private theorem hasEigen_of_det {B : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (h : (B-t • 1).det=0) : ∃ v : Fin 3 → ℝ, Module.End.HasEigenvector B.toLin' t v := by
  obtain ⟨v,hv,h0⟩ := exists_mulVec_eq_zero_iff.mpr h
  refine ⟨v,(Module.End.hasEigenvector_iff).mpr ⟨(Module.End.mem_eigenspace_iff).mpr ?_,hv⟩⟩
  change (B-t • 1).mulVecLin v = 0 at h0
  rw [show (B-t • 1).mulVecLin = B.mulVecLin - t • (1:Matrix (Fin 3) (Fin 3) ℝ).mulVecLin by
    simp] at h0
  simpa only [LinearMap.sub_apply,LinearMap.smul_apply,mulVecLin_apply,one_mulVec,
    sub_eq_zero,Matrix.toLin'_apply] using h0

theorem real_coordinate_split {B : Matrix (Fin 3) (Fin 3) ℝ} {l m r : ℝ}
    (hl : l<m) (hm : m<r)
    (hl0 : (B-l • 1).det=0) (hm0 : (B-m • 1).det=0) (hr0 : (B-r • 1).det=0) :
    ∃ C : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ), ∀ v,
      C (B *ᵥ v) = fun i => (![l,m,r] : Fin 3 → ℝ) i * C v i := by
  let μ : Fin 3 → ℝ := ![l,m,r]
  have hi : Function.Injective μ := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [μ] <;> linarith
  have hE (i : Fin 3) : ∃ v : Fin 3 → ℝ, Module.End.HasEigenvector B.toLin' (μ i) v := by
    apply hasEigen_of_det
    fin_cases i
    · exact hl0
    · exact hm0
    · exact hr0
  choose v hv using hE
  have hLI := Module.End.eigenvectors_linearIndependent' B.toLin' μ hi v hv
  let b := basisOfLinearIndependentOfCardEqFinrank hLI
    (show Fintype.card (Fin 3) = Module.finrank ℝ (Fin 3 → ℝ) by simp)
  have hb (i : Fin 3) : b i = v i := by simp [b]
  have hEq (i : Fin 3) : B.toLin' (b i) = μ i • b i := by
    rw [hb]
    exact Module.End.mem_eigenspace_iff.mp (Module.End.hasEigenvector_iff.mp (hv i)).1
  refine ⟨b.equivFun.toContinuousLinearEquiv,fun w => ?_⟩
  have HH : b.equivFun.toLinearMap.comp B.toLin' =
      (Matrix.diagonal μ).toLin'.comp b.equivFun.toLinearMap := by
    apply b.ext
    intro i
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,hEq,map_smul,Matrix.toLin'_apply]
    ext j
    simp only [Pi.smul_apply,smul_eq_mul,Matrix.mulVec_diagonal,Module.Basis.equivFun_self]
    by_cases h : i=j
    · subst j; rfl
    · simp [h]
  ext i
  have hh := congrArg (fun v : Fin 3 → ℝ => v i) (LinearMap.congr_fun HH w)
  simpa only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_toContinuousLinearEquiv,
    Matrix.toLin'_apply,Matrix.mulVec_diagonal,μ] using hh

def splitEigen : (ℝ × (Fin 3 → ℝ)) ≃L[ℝ] (Hidden × ℝ) :=
  (show (ℝ × (Fin 3 → ℝ)) ≃ₗ[ℝ] (Hidden × ℝ) from
    { toFun := fun h => ((h.1,h.2 0,h.2 1),h.2 2)
      invFun := fun h => (h.1.1,![h.1.2.1,h.1.2.2,h.2])
      left_inv := by
        rintro ⟨a,f⟩
        change (a,![f 0,f 1,f 2]) = (a,f)
        refine Prod.ext rfl ?_
        funext i
        fin_cases i <;> rfl
      right_inv := by rintro ⟨⟨a,b,c⟩,r⟩;rfl
      map_add' := by rintro ⟨a,u⟩ ⟨b,v⟩; rfl
      map_smul' := by rintro q ⟨a,u⟩; rfl }).toContinuousLinearEquiv

theorem spectrum_trap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure]
    {f : E → E} {A : E →L[ℝ] E} {w : E} (hd : HasStrictFDerivAt f A w)
    (P : E ≃L[ℝ] (ℝ × (Fin 3 → ℝ))) (B : Matrix (Fin 3) (Fin 3) ℝ)
    (hP : ∀ v, P (A (P.symm v)) = (v.1,B *ᵥ v.2))
    {l m r : ℝ} (hl : 0<l) (hlm : l<m) (hm : m<1) (hr : 1<r)
    (hl0 : (B-l • 1).det=0) (hm0 : (B-m • 1).det=0) (hr0 : (B-r • 1).det=0) :
    MAIS.Cone.LocalTrap ν f w := by
  obtain ⟨S,hS⟩ := real_coordinate_split hlm (hm.trans hr) hl0 hm0 hr0
  let T := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr S
  let C := (P.trans T).trans splitEigen
  let D := C.toContinuousLinearMap.comp (A.comp C.symm.toContinuousLinearMap)
  haveI : (ν.map C).IsAddHaarMeasure := C.isAddHaarMeasure_map ν
  have hfd : HasStrictFDerivAt (fun x => C (f (C.symm x))) D (C w) := by
    have hD : HasStrictFDerivAt f A (C.symm (C w)) := by simpa using hd
    have h0 := hD.comp (C w) (C.symm.toContinuousLinearMap.hasStrictFDerivAt (x:=C w))
    have h1 := (C.toContinuousLinearMap.hasStrictFDerivAt (x:=f (C.symm (C w)))).comp (C w) h0
    simpa [D,Function.comp_apply] using h1
  have hD (h : Hidden) (u : ℝ) : D (h,u) = ((h.1,l*h.2.1,m*h.2.2),r*u) := by
    let v := P (C.symm (h,u))
    have hq : C (C.symm (h,u)) = (h,u) := C.apply_symm_apply _
    change splitEigen (T v) = (h,u) at hq
    have hq0 : v.1=h.1 := congrArg (fun x : Hidden × ℝ => x.1.1) hq
    have hq1 : S v.2 0=h.2.1 := congrArg (fun x : Hidden × ℝ => x.1.2.1) hq
    have hq2 : S v.2 1=h.2.2 := congrArg (fun x : Hidden × ℝ => x.1.2.2) hq
    have hq3 : S v.2 2=u := congrArg (fun x : Hidden × ℝ => x.2) hq
    have hh := hP v
    rw [show P.symm v = C.symm (h,u) from P.symm_apply_apply _] at hh
    change splitEigen (T (P (A (C.symm (h,u))))) = _
    rw [hh]
    change ((v.1,S (B *ᵥ v.2) 0,S (B *ᵥ v.2) 1),S (B *ᵥ v.2) 2) = _
    simp only [hS,hq0,hq1,hq2,hq3]
    rfl
  apply MAIS.Cone.localTrap_pull ν C f w
  refine MAIS.Cone.block_trap_null (ν.map C) hfd (lower:=1) (upper:=r)
    (by simpa using hr) zero_le_one ?_ ?_ (1:ℝ) one_ne_zero
  · rintro ⟨h,u⟩
    rw [hD]
    simp only [Prod.norm_def,Real.norm_eq_abs,one_mul,abs_mul,abs_of_pos hl,abs_of_pos (hl.trans hlm)]
    exact max_le_max le_rfl (max_le_max
      (mul_le_of_le_one_left (abs_nonneg _) (hlm.trans hm).le)
      (mul_le_of_le_one_left (abs_nonneg _) hm.le))
  · rintro ⟨h,u⟩
    rw [hD]
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (zero_lt_one.trans hr),le_refl]

theorem true_pencil_trap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ν : Measure E) [ν.IsAddHaarMeasure]
    {f : E → E} {A : E →L[ℝ] E} {w : E} (hd : HasStrictFDerivAt f A w)
    (P : E ≃L[ℝ] (ℝ × (Fin 3 → ℝ))) {q x y z : ℝ}
    (hP : ∀ v, P (A (P.symm v)) = (v.1,alternatingJac3 q x y z *ᵥ v.2))
    (hq : 0<q) (hq' : q<1) (hx0 : x ≠ 0) (hz0 : z ≠ 0)
    (hx : |x| ≤ (1-q^2)/6) (hy : |y| ≤ (1-q^2)/6) (hz : |z| ≤ (1-q^2)/6) :
    MAIS.Cone.LocalTrap ν f w := by
  obtain ⟨l,m,r,hl,hlm,hm,hr,hl0,hm0,hr0⟩ := exact_three_real_roots hq hq' hx0 hz0 hx hy hz
  exact spectrum_trap ν hd P (alternatingJac3 q x y z) hP hl hlm hm hr hl0 hm0 hr0

#print axioms real_coordinate_split
#print axioms spectrum_trap
#print axioms true_pencil_trap
end MAIS.CoinLine.Parity.SingleTail
