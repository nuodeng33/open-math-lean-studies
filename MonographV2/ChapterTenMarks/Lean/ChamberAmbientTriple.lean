import ChamberAmbientGraph
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Matrix Module
open Perturbed.Chamber Perturbed.Five StructureCompetition.SevenMarks
noncomputable section
def sliceIndex (q : Fin 3) : Fin 43 := ⟨dir (cols q 2),by fin_cases q <;> decide⟩
def sliceInv (k : Fin 43) : Option (Fin 3) :=
  if k=3 then some 0 else if k=5 then some 1 else if k=6 then some 2 else none
theorem sliceInv_left (q : Fin 3) : sliceInv (sliceIndex q)=some q := by fin_cases q <;> decide
theorem sliceInv_right (k : Fin 43) (q : Fin 3) (h : sliceInv k=some q) : sliceIndex q=k := by
  revert k q; decide +kernel
theorem outside_inv (k : Fin 43) : sliceInv k=none ↔ k.val≠3 ∧ k.val≠5 ∧ k.val≠6 := by
  revert k; decide +kernel
theorem ordinaryDir_eq (q : Fin 3) (k : Fin 43) :
    ordinaryDir (cols q 2) k = if k=sliceIndex q then 1 else 0 := by
  have he : k.val = dir (cols q 2) ↔ k=sliceIndex q := ⟨fun e=>Fin.ext e,fun e=>congrArg Fin.val e⟩
  simp [ordinaryDir,he]

def targetTriple (H : Fin 35 → Target → ℝ) (v : Fin 3 → Fin 35) (y : Target) : Target :=
  fun k => match sliceInv k with
    | none => y k
    | some i => H (v i) y

theorem targetTriple_analytic (H : Fin 35 → Target → ℝ) (v : Fin 3 → Fin 35)
    (ha : ∀ t,AnalyticAt ℝ (H t) (targetOf baseR)) :
    AnalyticAt ℝ (targetTriple H v) (targetOf baseR) := by
  apply analyticAt_pi_iff.mpr
  intro k
  cases h : sliceInv k with
  | none =>
    simp only [targetTriple,h]
    apply ContDiffAt.analyticAt
    fun_prop
  | some i =>
    simpa [targetTriple,h] using ha (v i)

theorem targetTriple_deriv (H : Fin 35 → Target → ℝ) (v : Fin 3 → Fin 35)
    (ha : ∀ t,AnalyticAt ℝ (H t) (targetOf baseR)) (w : Target) (k : Fin 43) :
    fderiv ℝ (targetTriple H v) (targetOf baseR) w k =
      match sliceInv k with
      | none => w k
      | some i => fderiv ℝ (H (v i)) (targetOf baseR) w := by
  have hd := (targetTriple_analytic H v ha).differentiableAt
  have h := congrArg (fun L : Target →L[ℝ] ℝ => L w) (fderiv_apply hd k)
  cases e : sliceInv k with
  | none =>
    have he : (fun y => targetTriple H v y k) = fun y => y k := by funext y;simp [targetTriple,e]
    rw [he] at h
    have hp := (ContinuousLinearMap.proj (R:=ℝ) k).fderiv (x:=targetOf baseR)
    change (fderiv ℝ (⇑(ContinuousLinearMap.proj (R:=ℝ) k)) (targetOf baseR)) w = _ at h
    rw [hp] at h
    exact h.symm
  | some i =>
    have he : (fun y => targetTriple H v y k) = H (v i) := by funext y;simp [targetTriple,e]
    rw [he] at h
    exact h.symm

theorem targetTriple_inj (H : Fin 35 → Target → ℝ) (v : Fin 3 → Fin 35)
    (ha : ∀ t,AnalyticAt ℝ (H t) (targetOf baseR))
    (hi : LinearIndependent ℝ (fun i => targetWallGrad (H (v i)))) :
    Function.Injective (fderiv ℝ (targetTriple H v) (targetOf baseR)) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i => targetWallGrad (H (v i))
  have hdet : M.det≠0 :=
    ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_row_iff_isUnit.mp hi)).ne_zero
  have ker (w : Target) (hw : fderiv ℝ (targetTriple H v) (targetOf baseR) w=0) : w=0 := by
    let b : Fin 3 → ℝ := fun i => w (sliceIndex i)
    have expan : w=∑ i : Fin 3,b i • ordinaryDir (cols i 2) := by
      funext k
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ordinaryDir_eq]
      cases e : sliceInv k with
      | none =>
        have hn (i : Fin 3) : k≠sliceIndex i := by intro he;rw [he,sliceInv_left] at e;contradiction
        simp only [hn,ite_false,mul_zero,Finset.sum_const_zero]
        have hz := congrFun hw k
        rw [targetTriple_deriv H v ha w k,e] at hz
        exact hz
      | some j =>
        have hk := sliceInv_right k j e
        rw [←hk]
        have hinj : Function.Injective sliceIndex := fun i j eq => Option.some.inj ((sliceInv_left i).symm.trans (congrArg sliceInv eq |>.trans (sliceInv_left j)))
        simp only [hinj.eq_iff]
        rw [Finset.sum_eq_single j]
        · simp [b]
        · intro j' _ hn
          simp [Ne.symm hn]
        · simp
    have hb : M *ᵥ b=0 := by
      funext i
      have hz := congrFun hw (sliceIndex i)
      rw [targetTriple_deriv H v ha w (sliceIndex i),sliceInv_left,expan] at hz
      simp only [map_sum,map_smul,smul_eq_mul] at hz
      change (∑ j, M i j * b j)=0
      simpa only [mul_comm,Pi.zero_apply,M,targetWallGrad] using hz
    have hb' : b=0 := by
      apply Matrix.mulVec_injective_of_det_ne_zero hdet
      rw [Matrix.mulVec_zero];exact hb
    rw [expan]
    simp [hb']
  intro x y he
  exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub,he,sub_self]))

theorem tripleMap_local_unique (H : Fin 35 → Target → ℝ) (v : Fin 3 → Fin 35)
    (ha : ∀ t,AnalyticAt ℝ (H t) (targetOf baseR))
    (hi : LinearIndependent ℝ (fun i => targetWallGrad (H (v i)))) :
    ∃ U : Set Target,U∈𝓝 (targetOf baseR) ∧ Set.InjOn (targetTriple H v) U := by
  let G := targetTriple H v
  let L := fderiv ℝ G (targetOf baseR)
  have inj : Function.Injective L.toLinearMap := targetTriple_inj H v ha hi
  have bij : Function.Bijective L.toLinearMap :=
    ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (rfl : finrank ℝ Target=finrank ℝ Target)).mp inj⟩
  let e := (LinearEquiv.ofBijective _ bij).toContinuousLinearEquiv
  have he : fderiv ℝ G (targetOf baseR)=(e:Target→L[ℝ]Target) := rfl
  have hs := (targetTriple_analytic H v ha).hasStrictFDerivAt
  rw [he] at hs
  let h := hs.toOpenPartialHomeomorph G
  exact ⟨h.source,h.open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source,h.injOn⟩

theorem targetTriple_eq (H : Fin 35 → Target → ℝ) (v : Fin 3 → Fin 35) (x y : Target)
    (ho : outsideOf x=outsideOf y) (hz : ∀ i,H (v i) x=H (v i) y) :
    targetTriple H v x=targetTriple H v y := by
  funext k
  cases e : sliceInv k with
  | none =>
    simp only [targetTriple,e]
    exact congrFun ho ⟨k,(outside_inv k).mp e⟩
  | some i => simpa [targetTriple,e] using hz i

#print axioms tripleMap_local_unique
end
end Chapter10.WeakJacobian.Paper.Pert
