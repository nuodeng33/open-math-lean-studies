import FiveDet
import FiveProduct
import PertPrograms
namespace Chapter10.WeakJacobian.Paper.Pert
open Matrix Perturbed.Five Perturbed.Bridge Chapter10.SevenMarkRationalCertificate StructureCompetition.SevenMarks
noncomputable section
def commonV (j : Fin 5) (i : Fin 45) : ℝ := (entry Perturbed.Five.K i.val j.val:ℝ)
private theorem fold (R : ℕ → ℚ) (m : ℕ) : (List.range m).foldl (fun a k => a+R k) (0:ℚ) = ∑ k ∈ Finset.range m,R k := by
  induction m with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.foldl_append,Finset.sum_range_succ,← ih];rfl
private theorem dotcast (X : List (List ℚ)) (i : ℕ) (j : Fin 5) :
    (∑ b : Fin 45, (entry X i b.val:ℝ)*commonV j b) =
     (dot X Perturbed.Five.K i j.val:ℝ) := by
  unfold commonV
  norm_cast
  rw [Fin.sum_univ_eq_sum_range (fun b => entry X i b * entry Perturbed.Five.K b j.val),←fold]
  rfl
theorem output_five_directions (k : Fin 43) (j : Fin 5) :
    (eYout k.val).jet baseR (commonV j) = (if k.val=dir j then 1 else 0:ℝ) := by
  rw [Expr.jet_sum]
  simp_rw [output_real_entry k]
  change (∑ b : Fin 45,(entry Perturbed.Tab.top k.val b.val:ℝ)*commonV j b)=_
  rw [dotcast,kernelCorrect (⟨k.val,by omega⟩ : Fin 45) j]
  split <;> norm_num
theorem coeff_five_directions (i : Fin 6) (j : Fin 5) :
    (coeffExpr i).jet baseR (commonV j) = (entry A i.val j.val:ℝ) := by
  rw [Expr.jet_sum]
  simp_rw [jets_entry]
  rw [dotcast,coefficientProduct i j]
theorem physical_row (t : ℝ) (hr : Example.R true t=0) (j : Fin 5) :
    (fderiv ℝ (response t) baseR) (commonV j) = weakReal t j / den t := by
  have h:=normal_direction t (commonV j)
  simp_rw [coeff_five_directions] at h
  have hp : HasDerivAt (fun s : ℝ => baseR+s • commonV j) (commonV j) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (commonV j)).const_add baseR)
  have hd : HasFDerivAt (response t) (fderiv ℝ (response t) baseR) (baseR+(0:ℝ) •commonV j) := by
    simpa only [zero_smul,add_zero] using (response_diff baseR t).hasFDerivAt
  have h2 := HasFDerivAt.comp_hasDerivAt (f:=fun s : ℝ => baseR + s • commonV j)
    (l:=response t) (0:ℝ) hd hp
  change HasDerivAt (fun s : ℝ => response t (fun i => baseR i + s * commonV j i)) _ 0 at h2
  rw [h2.unique h]
  simp [normalLin,comb,weakReal,Perturbed.Five.polyR,aCoeff]
  field_simp [den_ne hr]
theorem five_moving_directions (f : Fin 7 → ℝ) (hf : ∀ i, (rootBox i).holds (f i))
    (hr : ∀ i, Example.R true (f i)=0) (u : Fin 7 → Raw45 → ℝ)
    (hu : ∀ i, AnalyticAt ℝ (u i) baseR) (h0 : ∀ i, u i baseR=f i)
    (v : Fin 5 → Fin 7) (hv : StrictMono v) :
    Matrix.det (fun i j : Fin 5 => fderiv ℝ (movingNormal (u (v i))) baseR (commonV j)) ≠ 0 := by
  have hh := arbitrary_ordered_det f hf v hv
  let H : Matrix (Fin 5) (Fin 5) ℝ := fun i j => weakReal (f (v i)) j
  let d (i : Fin 5) := (den (f (v i)))⁻¹
  have eq : (fun i j : Fin 5 => fderiv ℝ (movingNormal (u (v i))) baseR (commonV j)) = Matrix.diagonal d * H := by
    funext i j
    rw [movingNormal_deriv _ (hr _) _ (hu _) (h0 _),physical_row _ (hr _),Matrix.diagonal_mul]
    simp only [d,H,div_eq_mul_inv,mul_comm]
  rw [eq,Matrix.det_mul,Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => inv_ne_zero (den_ne (hr _)))) hh
theorem actual_five_moving_minors : ∃ (f : Fin 7 → ℝ) (u : Fin 7 → Raw45 → ℝ),
    StrictMono f ∧ (∀ i, Example.R true (f i)=0) ∧
    (∀ i, StructureCompetition.Transition45.Branch rootResidual 0 baseR (f i) (u i)) ∧
    (∀ i, AnalyticAt ℝ (u i) baseR) ∧ ∀ v : Fin 5 → Fin 7, StrictMono v →
    Matrix.det (fun i j : Fin 5 => fderiv ℝ (movingNormal (u (v i))) baseR (commonV j)) ≠ 0 := by
  obtain ⟨f,fm,fr,fb⟩ := exist_all_roots
  choose u ha hb using fun i => real_root_branch (f i) (fr i)
  exact ⟨f,u,fm,fr,hb,ha,five_moving_directions _ fb fr _ ha (fun i => (hb i).start)⟩
#print axioms output_five_directions
#print axioms actual_five_moving_minors
end
end Chapter10.WeakJacobian.Paper.Pert
