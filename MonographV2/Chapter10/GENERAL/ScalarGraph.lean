import GraphCover
namespace MF01.General
open Set
noncomputable section
abbrev R2 := Fin 2 → ℝ
variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀] [FiniteDimensional ℝ P₀]

def insertCoord (j : Fin 3) (w : R2 × ℝ) : R3 := j.insertNth w.2 w.1

theorem insertCoord_smooth (j:Fin 3) : ContDiff ℝ 1 (insertCoord j) := by
  apply contDiff_pi.mpr
  intro i
  by_cases hij : i=j
  · subst i
    simpa only [insertCoord,Fin.insertNth_apply_same] using
      (contDiff_snd : ContDiff ℝ 1 (Prod.snd : R2 × ℝ → ℝ))
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij
    simpa only [insertCoord,Fin.insertNth_apply_succAbove,Function.comp_def] using
      (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) k).comp contDiff_fst

theorem insertCoord_self (j:Fin 3) (x:R3) : insertCoord j (j.removeNth x,x j)=x :=
  Fin.insertNth_self_removeNth j x

theorem insertCoord_shift (j:Fin 3) (z:R2) (a:ℝ) :
    insertCoord j (z,a) = insertCoord j (z,0) + a • e j := by
  funext i
  by_cases hi:i=j
  · subst i
    simp [insertCoord,e]
  · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
    simp [insertCoord,e,Fin.succAbove_ne]

theorem insertCoord_hasDeriv (j:Fin 3) (z:R2) (a:ℝ) :
    HasDerivAt (fun t => insertCoord j (z,t)) (e j) a := by
  have heq : (fun t : ℝ => insertCoord j (z,t)) = fun t => insertCoord j (z,0) + t • e j :=
    funext (insertCoord_shift j z)
  rw [heq]
  simpa only [zero_add,one_smul,id_eq] using
    (hasDerivAt_const a (insertCoord j (z,0))).fun_add ((hasDerivAt_id a).smul_const (e j))

theorem real_clm_invertible (A : ℝ →L[ℝ] ℝ) (h : A 1 ≠ 0) : A.IsInvertible := by
  rw [ContinuousLinearMap.isInvertible_iff_isHomeomorph]
  have heq : (A : ℝ→ℝ) = fun t => A 1 • t := by
    funext t
    have ht : A (t • (1:ℝ)) = t • A 1 := A.map_smul t 1
    simpa [smul_eq_mul,mul_comm] using ht
  rw [heq]
  exact (Homeomorph.smulOfNeZero (A 1) h).isHomeomorph

def scalarReg (F : P₀ × R3 → ℝ) (j:Fin 3) : Set (P₀ × R3) :=
  {w | F w = 0 ∧ fderiv ℝ (fun u => F (w.1,u)) w.2 (e j) ≠ 0}

def scalarPacked (F : P₀ × R3 → ℝ) (j:Fin 3) (w : (P₀ × R2) × ℝ) : ℝ :=
  F (w.1.1,insertCoord j (w.1.2,w.2))

omit [FiniteDimensional ℝ P₀] in
theorem scalarPacked_smooth {F : P₀ × R3 → ℝ} (hF : ContDiff ℝ 1 F) (j:Fin 3) :
    ContDiff ℝ 1 (scalarPacked F j) := by
  unfold scalarPacked
  have hi := insertCoord_smooth j
  fun_prop

theorem scalarReg_graph {F : P₀ × R3 → ℝ} (hF : ContDiff ℝ 1 F) (j:Fin 3) :
    ∃ (ψ : ℕ → P₀ × R2 → ℝ) (s : ℕ → Set (P₀ × R2)),
      (∀ i, DifferentiableOn ℝ (ψ i) (s i)) ∧
      ∀ (p : P₀) (u : R3), (p,u)∈scalarReg F j →
        ∃ i, (p,j.removeNth u)∈s i ∧ ψ i (p,j.removeNth u)=u j := by
  have hs := scalarPacked_smooth hF j
  obtain ⟨ψ,s,hψ,hcover⟩ := regular_graph_cover (y := (0:ℝ)) hs
  refine ⟨ψ,s,hψ,?_⟩
  intro p u hu
  let w : (P₀ × R2) × ℝ := ((p,j.removeNth u),u j)
  have hw : w ∈ regularLevel (scalarPacked F j) 0 := by
    constructor
    · simpa [w,scalarPacked,insertCoord_self] using hu.1
    · apply real_clm_invertible
      let A := fderiv ℝ (scalarPacked F j) w ∘L ContinuousLinearMap.inr ℝ (P₀ × R2) ℝ
      have hA : HasDerivAt (fun t => scalarPacked F j (w.1,t)) (A 1) w.2 := by
        have he' : HasFDerivAt (fun t:ℝ => (w.1,t)) (ContinuousLinearMap.inr ℝ (P₀ × R2) ℝ) w.2 := by
          convert (hasFDerivAt_const w.1 w.2).prodMk (hasFDerivAt_id w.2) using 1 <;> rfl
        have he : HasDerivAt (fun t:ℝ => (w.1,t)) (0,1) w.2 := he'.hasDerivAt
        have H := (hs.differentiable one_ne_zero w).hasFDerivAt.comp_hasDerivAt_of_eq w.2 he rfl
        simpa [A,Function.comp_def] using H
      have hslice : DifferentiableAt ℝ (fun z:R3 => F (p,z)) u :=
        (hF.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero u
      have htrue := hslice.hasFDerivAt.comp_hasDerivAt_of_eq (u j)
        (insertCoord_hasDeriv j (j.removeNth u) (u j)) (insertCoord_self j u).symm
      have heq : A 1 = fderiv ℝ (fun z:R3 => F (p,z)) u (e j) :=
        hA.unique (by simpa [scalarPacked,w,Function.comp_def] using htrue)
      exact heq ▸ hu.2
  obtain ⟨i,z,hz,he⟩ := mem_iUnion.mp (hcover hw)
  have h1 : z=(p,j.removeNth u) := congrArg Prod.fst he
  subst z
  exact ⟨i,hz,congrArg Prod.snd he⟩

#print axioms scalarReg_graph
end
end MF01.General
