import ChamberSphereActual
namespace Chapter10.WeakJacobian.Paper.Pert
open Matrix Filter Topology
open Chapter10.SevenMarkRationalCertificate Perturbed.Five
open StructureCompetition.SevenMarks
noncomputable section
set_option linter.unusedSimpArgs false

def dirIndex (j : Fin 5) : Fin 45 := ⟨dir j,by fin_cases j <;> decide⟩
def dirInv (k : Fin 45) : Option (Fin 5) :=
  if k=43 then some 0 else if k=44 then some 1 else if k=3 then some 2
    else if k=5 then some 3 else if k=6 then some 4 else none
theorem dirInv_left (j : Fin 5) : dirInv (dirIndex j)=some j := by fin_cases j <;> decide
theorem dirInv_right (k : Fin 45) (j : Fin 5) (h : dirInv k=some j) : dirIndex j=k := by
  revert k j
  decide +kernel

private theorem foldq (R : ℕ → ℚ) (m : ℕ) :
    (List.range m).foldl (fun a k => a+R k) (0:ℚ) = ∑ k ∈ Finset.range m,R k := by
  induction m with
  | zero => simp
  | succ n ih => rw [List.range_succ,List.foldl_append,Finset.sum_range_succ,← ih];rfl

theorem coordsD_common (j : Fin 5) (k : Fin 45) :
    fderiv ℝ coords baseR (commonV j) k = if k=dirIndex j then 1 else 0 := by
  have expan : commonV j = ∑ b : Fin 45, commonV j b • basisVec b := by
    funext k
    simp [Finset.sum_apply,basisVec]
  conv_lhs => rw [expan,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coords_deriv_entry]
  change (∑ b : Fin 45, commonV j b * (entry Perturbed.Tab.top k.val b.val:ℝ)) = _
  simp_rw [mul_comm (commonV j _)]
  have he : (∑ b : Fin 45, (entry Perturbed.Tab.top k.val b.val:ℝ)*commonV j b) =
     (dot Perturbed.Tab.top Perturbed.Five.K k.val j.val:ℝ) := by
    unfold commonV
    norm_cast
    rw [Fin.sum_univ_eq_sum_range (fun b => entry Perturbed.Tab.top k.val b * entry Perturbed.Five.K b j.val),←foldq]
    rfl
  rw [he,kernelCorrect k j]
  by_cases h : k=dirIndex j
  · subst k
    simp [dirIndex]
  · have hn : k.val≠dir j := fun eq => h (Fin.ext eq)
    simp [h,hn]

def fiveMark (i : Fin 5) : Fin 7 := ⟨i.val,by omega⟩
theorem fiveMark_mono : StrictMono fiveMark := by intro i j h; exact h

def jointAll (u : Fin 7 → Raw45 → ℝ) (x : Raw45) : Raw45 :=
  fun k => match dirInv k with
    | none => coords x k
    | some j => movingNormal (u (fiveMark j)) x

theorem joint_analytic (f : Fin 7 → ℝ) (u : Fin 7 → Raw45 → ℝ)
    (hr : ∀ i,Example.R true (f i)=0) (ha : ∀ i,AnalyticAt ℝ (u i) baseR)
    (h0 : ∀ i,u i baseR=f i) :
    AnalyticAt ℝ (jointAll u) baseR := by
  apply analyticAt_pi_iff.mpr
  intro k
  cases h : dirInv k with
  | none => simpa [jointAll,h] using (analyticAt_pi_iff.mp coords_analytic k)
  | some j => simpa [jointAll,h] using movingNormal_analytic _ (hr _) _ (ha _) (h0 _)

theorem joint_deriv_row (f : Fin 7 → ℝ) (u : Fin 7 → Raw45 → ℝ)
    (hr : ∀ i,Example.R true (f i)=0) (ha : ∀ i,AnalyticAt ℝ (u i) baseR)
    (h0 : ∀ i,u i baseR=f i) (w : Raw45) (k : Fin 45) :
    fderiv ℝ (jointAll u) baseR w k = match dirInv k with
      | none => fderiv ℝ coords baseR w k
      | some j => fderiv ℝ (movingNormal (u (fiveMark j))) baseR w := by
  have hj := (joint_analytic f u hr ha h0).differentiableAt.hasFDerivAt
  have hp := (ContinuousLinearMap.proj (R:=ℝ) k).hasFDerivAt.comp baseR hj
  have hp' : HasFDerivAt (fun x => jointAll u x k)
      ((ContinuousLinearMap.proj (R:=ℝ) k) ∘L fderiv ℝ (jointAll u) baseR) baseR := hp
  cases h : dirInv k with
  | none =>
    have eq : (fun x => jointAll u x k) = (fun x => coords x k) := by funext x; simp [jointAll,h]
    rw [eq] at hp'
    have hc := (ContinuousLinearMap.proj (R:=ℝ) k).hasFDerivAt.comp baseR coords_analytic.differentiableAt.hasFDerivAt
    exact congrArg (fun L : Raw45 →L[ℝ] ℝ => L w) (hp'.unique hc)
  | some j =>
    have eq : (fun x => jointAll u x k) = movingNormal (u (fiveMark j)) := by funext x; simp [jointAll,h]
    rw [eq] at hp'
    exact congrArg (fun L : Raw45 →L[ℝ] ℝ => L w)
      (hp'.unique (movingNormal_analytic _ (hr _) _ (ha _) (h0 _)).differentiableAt.hasFDerivAt)

set_option maxHeartbeats 2000000 in
theorem joint_deriv_inj (f : Fin 7 → ℝ) (u : Fin 7 → Raw45 → ℝ)
    (hfb : ∀ i,(rootBox i).holds (f i)) (hr : ∀ i,Example.R true (f i)=0)
    (ha : ∀ i,AnalyticAt ℝ (u i) baseR) (h0 : ∀ i,u i baseR=f i) :
    Function.Injective (fderiv ℝ (jointAll u) baseR) := by
  have ker (w : Raw45) (hw : fderiv ℝ (jointAll u) baseR w=0) : w=0 := by
    let b : Fin 5 → ℝ := fun j => fderiv ℝ coords baseR w (dirIndex j)
    let v : Raw45 := ∑ j : Fin 5, b j • commonV j
    have e : fderiv ℝ coords baseR v=fderiv ℝ coords baseR w := by
      funext k
      simp only [v,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coordsD_common]
      cases h : dirInv k with
      | none =>
        have hj (j : Fin 5) : k≠dirIndex j := by
          intro he;rw [he,dirInv_left] at h;contradiction
        simp only [hj,ite_false,mul_zero,Finset.sum_const_zero]
        have hz := congrFun hw k
        rw [joint_deriv_row f u hr ha h0 w k,h] at hz
        exact hz.symm
      | some j =>
        have hk := dirInv_right k j h
        rw [←hk]
        have hinj : Function.Injective dirIndex := fun i j eq => Option.some.inj ((dirInv_left i).symm.trans (congrArg dirInv eq |>.trans (dirInv_left j)))
        simp only [hinj.eq_iff,eq_comm]
        rw [Finset.sum_eq_single j]
        · simp [b]
        · intro j' _ hn
          simp [hn,Ne.symm hn]
        · simp
    have wv : v=w := coords_deriv_injective e
    let A : Matrix (Fin 5) (Fin 5) ℝ := fun i j =>
      fderiv ℝ (movingNormal (u (fiveMark i))) baseR (commonV j)
    have hA : A.det≠0 := five_moving_directions f hfb hr u ha h0 fiveMark fiveMark_mono
    have hz : A *ᵥ b=0 := by
      funext i
      have hz := congrFun hw (dirIndex i)
      rw [joint_deriv_row f u hr ha h0,dirInv_left,←wv] at hz
      simp only [v,map_sum,map_smul,smul_eq_mul] at hz
      change (∑ j, A i j * b j)=0
      simpa only [mul_comm,Pi.zero_apply,A] using hz
    have hb : b=0 := by
      apply Matrix.mulVec_injective_of_det_ne_zero hA
      rw [Matrix.mulVec_zero];exact hz
    rw [←wv]
    simp [v,hb]
  intro x y e
  exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub,e,sub_self]))

#print axioms joint_deriv_inj
end
end Chapter10.WeakJacobian.Paper.Pert
