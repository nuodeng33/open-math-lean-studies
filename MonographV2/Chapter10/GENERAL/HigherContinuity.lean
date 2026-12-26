import HigherData
namespace MF01.General
open Polynomial
noncomputable section
variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]

theorem projection3_smooth {N:P₀→ℕ→P} {W:P₀→P} (hN:∀j,CoeffSmooth (fun p=>N p j))
    (hW:CoeffSmooth W) (k:ℕ) :
    ContDiff ℝ 1 (fun p=>projection3 (N p) k (W p)) := by
  apply contDiff_pi.mpr
  intro i
  have H := reduction_smooth hN hW k
  fin_cases i
  · simpa [projection3,reducedCoeff_apply] using H (2^k+2)
  · simpa [projection3,reducedCoeff_apply] using H (2^k+1)
  · simpa [projection3,reducedCoeff_apply] using H 3

theorem higherData_smooth {F:P₀→P} (hF:CoeffSmooth F) (m k:ℕ) :
    CoeffSmooth (fun p=>(higherData (F p) m k).Y) ∧
    CoeffSmooth (fun p=>(higherData (F p) m k).T) ∧
    ContDiff ℝ 1 (fun p=>(higherData (F p) m k).A) ∧
    ContDiff ℝ 1 (fun p=>(higherData (F p) m k).B) ∧
    ContDiff ℝ 1 (fun p=>(higherData (F p) m k).Cc) := by
  let Y := fun p=>higherY (F p) m k
  let R := fun p=>higherR (F p) m k
  let Rp := fun p=>higherRprev (F p) m k
  let T := fun p=>recoverTSteps (Y p) (R p) (2^(k+1)) (2^(k+1))
  let N := fun p=>recoverFlags (F p) m
  have hY : CoeffSmooth Y := recoverAt_smooth hF m _
  have hFp : CoeffSmooth (fun p=>higherFprev (F p) m k) := recoverAt_smooth hF m _
  have hR : CoeffSmooth R := coeffSmooth_sub (recoverAt_smooth hF m _) (coeffSmooth_pow hFp 2)
  have hRp : CoeffSmooth Rp := coeffSmooth_sub hFp (coeffSmooth_pow hY 2)
  have hT : CoeffSmooth T := recoverTSteps_smooth hY hR _ _
  have hN : ∀ j,CoeffSmooth (fun p=>N p j) := recoverFlags_smooth hF m
  have hCT := coeffSmooth_mul (coeffSmooth_mul (coeffSmooth_const (P₀:=P₀) (C 2)) hY) hT
  exact ⟨hY,hT,projection3_smooth hN hRp k,projection3_smooth hN (coeffSmooth_pow hT 2) k,
    projection3_smooth hN (coeffSmooth_add hR hCT) k⟩

/-- All output-coordinate higher gate recovery formulas are continuous
where the selected minor is nonzero and their recovered signed scale is nonzero. -/
theorem recoverHigherD_continuousAt {F:P₀→P} (hF:CoeffSmooth F) (m k:ℕ) (positive:Bool)
    (i j:Fin 3) (p:P₀) (n:ℕ)
    (hm:minor (higherData (F p) m k).A (higherData (F p) m k).B i j≠0)
    (he:recoverScale positive (higherData (F p) m k).A (higherData (F p) m k).B (higherData (F p) m k).Cc i j≠0) :
    ContinuousAt (fun q=>(recoverHigherD (F q) m k positive i j).coeff n) p := by
  let D := fun q=>higherData (F q) m k
  let e := fun q=>recoverScale positive (D q).A (D q).B (D q).Cc i j
  obtain ⟨hY,hT,hA,hB,hC⟩ := higherData_smooth hF m k
  have hAB : Continuous (fun q=>((D q).A,(D q).B,(D q).Cc)) :=
    hA.continuous.prodMk (hB.continuous.prodMk hC.continuous)
  have hE : ContinuousAt e p := by
    have hsc := recoverScale_continuousAt positive (D p).A (D p).B (D p).Cc i j hm
    exact ContinuousAt.comp (f := fun q : P₀ => ((D q).A,(D q).B,(D q).Cc)) hsc hAB.continuousAt
  have hE' : ContinuousAt (fun q=>(e q)⁻¹) p := hE.inv₀ he
  have hY' : ContDiff ℝ 1 (fun q=>((D q).Y-C ((D q).Y.coeff 0)).coeff n) :=
    coeffSmooth_sub hY (coeffSmooth_C (hY 0)) n
  change ContinuousAt (fun q=>(recoverD (e q) (D q).Y (D q).T).coeff n) p
  simp only [recoverD,coeff_add,coeff_C_mul]
  exact (hE.mul hY'.continuous.continuousAt).add (hE'.mul (hT n).continuous.continuousAt)

#print axioms higherData_smooth
#print axioms recoverHigherD_continuousAt
end
end MF01.General
