import ParitySingleAdapted
import ParitySingleZeroStructure

/-! Exact derivative coordinates on the physical (readout, hidden) state.
All normed-space transformations here are real finite-dimensional maps. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Matrix Finset Mixed MeasureTheory
open scoped Matrix Topology
set_option maxRecDepth 4096

def statePair : State ≃L[ℝ] (ℝ × Hidden) :=
  (show State ≃ₗ[ℝ] (ℝ × Hidden) from
    { toFun := fun S => S 0
      invFun := fun z _ => z
      left_inv := fun S => funext fun n => congrArg S (Subsingleton.elim 0 n)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearEquiv

theorem dir_eq_dot (M : Finset Site) (U : Hidden) :
    Frozen.dir M U = 2*dot (gradient0 M) U := by
  rw [Frozen.dir,sum_ite_mem,univ_inter]
  unfold gradient0 dot
  dsimp only
  rw [sum_mul,sum_mul,sum_mul,←sum_add_distrib,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [g,gate,x]
  ring

theorem physical_D_read {η : ℝ} {M : Finset Site} {S : State}
    (hs : a S=0) (hM : Frozen.Admits M (u S)) (V : State) :
    a (Frozen.D η M S V) =
      (1-limitQ η (u S))*a V+η*dot (gradient0 M) (u V) := by
  have H := Frozen.mixed (η:=η) M hs hM V Frozen.axis
  simp only [Frozen.pair,show a Frozen.axis = 1 from rfl,show u Frozen.axis = 0 from rfl,
    Frozen.dir_zero, mul_one,one_mul,mul_zero,zero_add,dot,Prod.fst_zero,Prod.snd_zero,add_zero] at H
  rw [dir_eq_dot] at H
  linarith only [H]

theorem physical_D_hidden {η : ℝ} {M : Finset Site} {S : State}
    (hs : a S=0) (hM : Frozen.Admits M (u S)) (V : State) :
    u (Frozen.D η M S V) = u V + (η*a V) • gradient0 M := by
  let W := u (Frozen.D η M S V)-u V-(η*a V) • gradient0 M
  have H := Frozen.mixed (η:=η) M hs hM V (Frozen.lift W)
  simp only [Frozen.pair,show a (Frozen.lift W) = 0 from rfl,show u (Frozen.lift W) = W from rfl,
    mul_zero,zero_mul,zero_add,add_zero,sub_zero,dir_eq_dot] at H
  have h0 : size W = 0 := by
    unfold W at H ⊢
    simp only [size,dot,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at H ⊢
    linear_combination H
  have hW : W = 0 := by
    unfold size at h0
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change W.1 = 0
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith only [h0,sq_nonneg W.2.1,sq_nonneg W.2.2]) (sq_nonneg _))
    · change W.2.1 = 0
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith only [h0,sq_nonneg W.1,sq_nonneg W.2.2]) (sq_nonneg _))
    · change W.2.2 = 0
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith only [h0,sq_nonneg W.1,sq_nonneg W.2.1]) (sq_nonneg _))
  exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hW)).trans (add_comm ..)

def dotCoords (e : Fin 3 → Hidden) : Hidden →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun := fun U i => dot U (e i)
  map_add' := by intro X Y;ext i; simp [dot];ring
  map_smul' := by intro a X;ext i; simp [dot,smul_eq_mul];ring

def IsDotON (e : Fin 3 → Hidden) : Prop :=
  ∀ i j : Fin 3, dot (e i) (e j) = if i=j then 1 else 0

theorem dotCoords_surj {e : Fin 3 → Hidden} (h : IsDotON e) : Function.Surjective (dotCoords e) := by
  intro f
  refine ⟨f 0 • e 0 + f 1 • e 1 + f 2 • e 2,?_⟩
  ext j
  change dot (f 0 • e 0 + f 1 • e 1 + f 2 • e 2) (e j) = f j
  have h0 : dot (f 0 • e 0 + f 1 • e 1 + f 2 • e 2) (e j) =
      f 0 * dot (e 0) (e j) + f 1 * dot (e 1) (e j) + f 2 * dot (e 2) (e j) := by
    simp only [dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [h0,h 0 j,h 1 j,h 2 j]
  fin_cases j <;> norm_num [Fin.ext_iff] <;> rfl

def realOrthoEquiv (e : Fin 3 → Hidden) (h : IsDotON e) :
    Hidden ≃L[ℝ] (Fin 3 → ℝ) :=
  (LinearEquiv.ofBijective (dotCoords e)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ Hidden = Module.finrank ℝ (Fin 3 → ℝ) from by
        simp [Hidden,Module.finrank_prod])).mpr (dotCoords_surj h),dotCoords_surj h⟩).toContinuousLinearEquiv

def rotateState : (ℝ × (Fin 3 → ℝ)) ≃L[ℝ] (ℝ × (Fin 3 → ℝ)) :=
  (show (ℝ × (Fin 3 → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin 3 → ℝ)) from
    { toFun := fun w => (w.2 2,![w.1,w.2 0,w.2 1])
      invFun := fun w => (w.2 0,![w.2 1,w.2 2,w.1])
      left_inv := by
        rintro ⟨a,v⟩
        refine Prod.ext ?_ ?_
        · rfl
        · funext i
          fin_cases i <;> rfl
      right_inv := by
        rintro ⟨a,v⟩
        refine Prod.ext ?_ ?_
        · rfl
        · funext i
          fin_cases i <;> rfl
      map_add' := by
        rintro ⟨a,v⟩ ⟨b,w⟩
        refine Prod.ext ?_ ?_
        · rfl
        · funext i
          fin_cases i <;> rfl
      map_smul' := by
        rintro r ⟨a,v⟩
        refine Prod.ext ?_ ?_
        · rfl
        · funext i
          fin_cases i <;> rfl }).toContinuousLinearEquiv

def stateChart (e : Fin 3 → Hidden) (h : IsDotON e) : State ≃L[ℝ] (ℝ × (Fin 3 → ℝ)) :=
  statePair.trans (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (realOrthoEquiv e h)).trans rotateState)

theorem chart_apply (e : Fin 3 → Hidden) (h : IsDotON e) (V : State) :
    stateChart e h V = (dot (u V) (e 2), ![a V,dot (u V) (e 0),dot (u V) (e 1)]) := rfl

def oneMaskJac (q x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-q,x,y;x,1,0;y,0,1]

theorem chart_deriv {η : ℝ} {M : Finset Site} {S : State}
    (hs : a S=0) (hM : Frozen.Admits M (u S))
    {e : Fin 3 → Hidden} (h : IsDotON e) {α β : ℝ}
    (hgrad : gradient0 M = α • e 0 + β • e 1) (V : State) :
    stateChart e h (Frozen.D η M S V) =
      let X := stateChart e h V
      (X.1,oneMaskJac (limitQ η (u S)-1) (η*α) (η*β) *ᵥ X.2) := by
  have hdot (i : Fin 3) :
      dot (u (Frozen.D η M S V)) (e i) =
        dot (u V) (e i)+η*a V*(α*dot (e 0) (e i)+β*dot (e 1) (e i)) := by
    rw [physical_D_hidden hs hM,hgrad]
    simp only [dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  have hread :
      a (Frozen.D η M S V) =
        (1-limitQ η (u S))*a V+η*(α*dot (u V) (e 0)+β*dot (u V) (e 1)) := by
    rw [physical_D_read hs hM,hgrad]
    simp only [dot,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [chart_apply,chart_apply]
  apply Prod.ext
  · rw [hdot 2,h 0 2,h 1 2];norm_num [Fin.ext_iff]
  · ext i
    fin_cases i
    · simp [oneMaskJac,mulVec,dotProduct,Fin.sum_univ_succ,hread];ring
    · simp [oneMaskJac,mulVec,dotProduct,Fin.sum_univ_succ,hdot 0,h 0 0,h 1 0];ring
    · simp [oneMaskJac,mulVec,dotProduct,Fin.sum_univ_succ,hdot 1,h 0 1,h 1 1];ring

theorem compatible_joint_form {η : ℝ} {M N : Finset Site} {S : State}
    (hs : a S=0) (hM : Frozen.Admits M (u S)) (hN : Frozen.Admits N (u S))
    {e : Fin 3 → Hidden} (h : IsDotON e) {α β γ : ℝ}
    (h0 : gradient0 M = α • e 0) (h1 : gradient0 N = β • e 0 + γ • e 1) (V : State) :
    stateChart e h (Frozen.D η N S (Frozen.D η M S V)) =
      let X := stateChart e h V
      (X.1,alternatingJac3 (limitQ η (u S)-1) (η*α) (η*β) (η*γ) *ᵥ X.2) := by
  rw [chart_deriv hs hN h h1,chart_deriv hs hM h (show gradient0 M=α • e 0+(0:ℝ) • e 1 from by simpa using h0)]
  simp only [mul_zero,mulVec_mulVec]
  rw [show oneMaskJac (limitQ η (u S)-1) (η*β) (η*γ) * oneMaskJac (limitQ η (u S)-1) (η*α) 0 =
      alternatingJac3 (limitQ η (u S)-1) (η*α) (η*β) (η*γ) from alternatingJac3_mul ..]

attribute [local instance] netHaar in
theorem physical_twoFlat_trap_of_ortho {η : ℝ} {M N : Finset Site} {S : State}
    (hs : a S=0) (hM : Frozen.Admits M (u S)) (hN : Frozen.Admits N (u S))
    (hb : balanced (u S)) {e : Fin 3 → Hidden} (h : IsDotON e) {α β γ : ℝ}
    (h0 : gradient0 M = α • e 0) (h1 : gradient0 N = β • e 0 + γ • e 1)
    (hq : 0 < limitQ η (u S)-1) (hq' : limitQ η (u S)-1 < 1)
    (hx0 : η*α ≠ 0) (hz0 : η*γ ≠ 0)
    (hx : |η*α| ≤ (1-(limitQ η (u S)-1)^2)/6)
    (hy : |η*β| ≤ (1-(limitQ η (u S)-1)^2)/6)
    (hz : |η*γ| ≤ (1-(limitQ η (u S)-1)^2)/6) :
    MAIS.Cone.LocalTrap parityVol (twoFlat η (M,N)) (coords 1 S) := by
  let P := (coords 1).symm.trans (stateChart e h)
  haveI : parityVol.IsAddHaarMeasure := (coords 1).isAddHaarMeasure_map (volume : Measure State)
  have hF := twoFlat_deriv (M:=(M,N)) (Frozen.admits_fixed (η:=η) hs hM hb)
  apply true_pencil_trap parityVol hF P _ hq hq' hx0 hz0 hx hy hz
  intro Z
  obtain ⟨V,rfl⟩ := (stateChart e h).surjective Z
  simpa [P,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe] using
    compatible_joint_form (η:=η) hs hM hN h h0 h1 V

#print axioms physical_D_hidden
#print axioms compatible_joint_form
#print axioms physical_twoFlat_trap_of_ortho
end MAIS.CoinLine.Parity.SingleTail
