import ChamberPhysical
import ChamberPair
namespace Chapter10.WeakJacobian.Paper.Pert
open Perturbed.Interval Perturbed.Five Perturbed.Chamber Perturbed.Bridge StructureCompetition.SevenMarks
noncomputable section
theorem lifted_normals {n:ℕ} (f:Fin 7→ℝ) (u:Fin 7→Raw45→ℝ) (hr:∀ i,Example.R true (f i)=0)
    (ha : ∀ i, AnalyticAt ℝ (u i) baseR) (h0 : ∀ i, u i baseR=f i)
    (s : Fin n → Fin 35) (h : LinearIndependent ℝ (fun i => normal f (s i))) :
    LinearIndependent ℝ (fun i => projectedNormal u (s i)) := by
  have eq (i : Fin n) : normal f (s i) = rowFactor f (s i) • projectedNormal u (s i) := by
    funext q; exact proj_connect f u hr ha h0 (s i) q
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg j
  have H := h (fun i => g i / rowFactor f (s i)) (by
    simp_rw [eq,smul_smul,div_mul_cancel₀ _ (rowFactor_ne _ hr _)]
    exact hg) j
  simpa [rowFactor_ne _ hr _,div_eq_zero_iff] using H
theorem actual_pair_normals (f:Fin 7→ℝ) (u:Fin 7→Raw45→ℝ) (hr:∀ i,Example.R true (f i)=0)
    (hf : ∀ i,(rootBox i).holds (f i))
    (ha : ∀ i, AnalyticAt ℝ (u i) baseR) (h0 : ∀ i, u i baseR=f i)
    (a b:Fin 35) (h:a<b) :
    LinearIndependent ℝ ![projectedNormal u a,projectedNormal u b] := by
  have he (g : Fin 35 → Fin 3 → ℝ) : (fun i : Fin 2 => g (![a,b] i)) = ![g a,g b] := by
    funext i;fin_cases i <;> rfl
  rw [← he]
  apply lifted_normals f u hr ha h0
  rw [he];exact norm_pair f hf a b h
end
end Chapter10.WeakJacobian.Paper.Pert
