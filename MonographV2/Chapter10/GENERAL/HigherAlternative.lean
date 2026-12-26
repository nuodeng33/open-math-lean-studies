import ReplaceFlag
namespace MF01.General
open Polynomial Filter Set
open scoped Topology
noncomputable section

theorem recoverScale_flip (b:Bool) (A B Cc:R3) (i j:Fin 3) :
    recoverScale (!b) A B Cc i j = -recoverScale b A B Cc i j := by
  cases b <;> simp [recoverScale]

theorem recoverD_neg (e:ℝ) (Y T:P) :
    recoverD (-e) Y T = -recoverD e Y T := by
  simp only [recoverD,map_neg,inv_neg]
  ring

theorem recoverHigherD_flip (F:P) (m k:ℕ) (positive:Bool) (i j:Fin 3) :
    recoverHigherD F m k (!positive) i j = -recoverHigherD F m k positive i j := by
  unfold recoverHigherD
  dsimp only
  rw [recoverScale_flip,recoverD_neg]

/-- Every nearby lift is accepted, regardless of its scale sign. The
chosen branch differs from the lift only by simultaneous factor exchange. -/
theorem recoverHigherD_either (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (h:topPlus u d m F)
    (k:ℕ) (hk:2≤k) (hkm:k+3≤m) (positive:Bool) (i j:Fin 3)
    (hm:minor (higherData F m k).A (higherData F m k).B i j≠0) :
    recoverHigherD F m k positive i j=gateD u d k ∨
    recoverHigherD F m k positive i j= -gateD u d k := by
  obtain ⟨_,_,hB,_⟩ := higherData_exact u d m F h k hk hkm
  have he : gateE d k≠0 := nonzero_scale_from_minor _ _ _ _ _ hm hB
  rcases lt_or_gt_of_ne he with hneg|hpos
  · have H := recoverHigherD_exact u d m F h k hk hkm false i j hm (by simpa using hneg)
    cases positive
    · exact Or.inl H
    · right
      simpa using (recoverHigherD_flip F m k false i j).trans (congrArg Neg.neg H)
  · have H := recoverHigherD_exact u d m F h k hk hkm true i j hm (by simpa using hpos)
    cases positive
    · right
      simpa using (recoverHigherD_flip F m k true i j).trans (congrArg Neg.neg H)
    · exact Or.inl H

theorem recoverHigherD_valid (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (h:topPlus u d m F)
    (k:ℕ) (hk:2≤k) (hkm:k+3≤m) (positive:Bool) (i j:Fin 3)
    (hm:minor (higherData F m k).A (higherData F m k).B i j≠0) :
    let D:=recoverHigherD F m k positive i j
    D∈canonicalSpace u d (k+1) ∧ D.coeff 0=0 ∧
      higherR F m k+D^2∈canonicalSpace u d (k+2) := by
  dsimp only
  have hR := (recovered_remainder u d m F h (k+3) (by omega) hkm).2
  change higherR F m k+gateD u d k^2∈canonicalSpace u d (k+2) at hR
  rcases recoverHigherD_either u d m F h k hk hkm positive i j hm with H|H
  · rw [H]
    exact ⟨gateD_mem u d k,gateD_const u d k,hR⟩
  · rw [H]
    refine ⟨?_,by simp [gateD_const],by simpa using hR⟩
    simpa using canonicalSpace_smul (gateD_mem u d k) (-1)

variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]

def higherValid (F:P₀→P) (m k:ℕ) (b:Bool) (i j:Fin 3) : Set P₀ :=
  {p | let D:=higherData (F p) m k
       minor D.A D.B i j≠0 ∧ recoverScale b D.A D.B D.Cc i j≠0}

theorem higherValid_open {F:P₀→P} (hF:CoeffSmooth F) (m k:ℕ) (b:Bool) (i j:Fin 3) :
    IsOpen (higherValid F m k b i j) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨_,_,hA,hB,hC⟩ := higherData_smooth hF m k
  let D := fun q=>higherData (F q) m k
  have hAB : Continuous (fun q=>((D q).A,(D q).B,(D q).Cc)) :=
    hA.continuous.prodMk (hB.continuous.prodMk hC.continuous)
  have hminor : Continuous (fun q=>minor (D q).A (D q).B i j) := by
    unfold minor
    exact (((continuous_apply i).comp hA.continuous).mul ((continuous_apply j).comp hB.continuous)).sub
      (((continuous_apply j).comp hA.continuous).mul ((continuous_apply i).comp hB.continuous))
  have hScale : ContinuousAt (fun q=>recoverScale b (D q).A (D q).B (D q).Cc i j) p := by
    exact ContinuousAt.comp (f := fun q:P₀=>((D q).A,(D q).B,(D q).Cc))
      (recoverScale_continuousAt b (D p).A (D p).B (D p).Cc i j hp.1) hAB.continuousAt
  have H1 : ∀ᶠ q in 𝓝 p, minor (D q).A (D q).B i j≠0 :=
    hminor.continuousAt (isOpen_ne.mem_nhds hp.1)
  have H2 : ∀ᶠ q in 𝓝 p, recoverScale b (D q).A (D q).B (D q).Cc i j≠0 :=
    hScale (isOpen_ne.mem_nhds hp.2)
  exact H1.and H2

theorem higherD_continuousOn {F:P₀→P} (hF:CoeffSmooth F) (m k:ℕ) (b:Bool) (i j:Fin 3) (n:ℕ) :
    ContinuousOn (fun p=>(recoverHigherD (F p) m k b i j).coeff n) (higherValid F m k b i j) :=
  fun p hp => (recoverHigherD_continuousAt hF m k b i j p n hp.1 hp.2).continuousWithinAt

#print axioms recoverHigherD_valid
#print axioms higherValid_open
#print axioms higherD_continuousOn
end
end MF01.General
