module

public import Batteries.Tactic.OpenPrivate
public import O5QuadraticLaw
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MAIS.SelectionEnergy (firstWeight secondWeight outputWeight coordinate)

/-! The true Clarke inclusion for the quadratic objective yields the
classical Euclidean equation on every positive time of an integral
(AC velocity) trajectory. -/
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy Filter Set MeasureTheory
open scoped Topology Interval
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

def qDirection (rate : ℝ) (p d : Params I G) : ℝ :=
  quadraticDataPartial p d + 2*rate*euclideanCovector p d

def qVelocity (rate : ℝ) (p : Params I G) : Params I G :=
  -((2*rate) • p + quadraticR p)

omit [Group G] [DecidableEq G] [DecidableEq I] in
theorem continuous_euclideanDirection (d : Params I G) :
    Continuous (fun x => euclideanCovector x d) := by
  simp [euclideanCovector,firstWeight,secondWeight,outputWeight,coordinate,smul_eq_mul]
  fun_prop

omit [DecidableEq G] [DecidableEq I] in
theorem continuous_qDirection (rate : ℝ) (d : Params I G) :
    Continuous (fun p => qDirection rate p d) :=
  (continuous_quadraticDataPartial d).add
    (continuous_const.mul (continuous_euclideanDirection d))

theorem continuous_qVelocity (rate : ℝ) :
    Continuous (qVelocity (I:=I) (G:=G) rate) := by
  unfold qVelocity
  exact (((continuous_const : Continuous fun _ : Params I G => 2*rate).smul continuous_id).add
    continuous_quadraticR).neg

omit [DecidableEq G] [DecidableEq I] in
def quadraticReachable (rate : ℝ) (p : Params I G) : Set (Params I G →L[ℝ] ℝ) :=
  {L | ∃ (x : ℕ → Params I G) (D : ℕ → Params I G →L[ℝ] ℝ),
    Tendsto x atTop (𝓝 p) ∧ Tendsto D atTop (𝓝 L) ∧
      ∀ n, HasFDerivAt (quadraticObjective rate) (D n) (x n)}

omit [DecidableEq G] [DecidableEq I] in
def quadraticClarke (rate : ℝ) (p : Params I G) : Set (Params I G →L[ℝ] ℝ) :=
  letI : ContinuousAdd ℝ := MAIS.SelectionEnergy.realContinuousAddPalomar
  letI : SMulCommClass ℝ ℝ ℝ := MAIS.SelectionEnergy.realSMulCommPalomar
  letI : ContinuousConstSMul ℝ ℝ := MAIS.SelectionEnergy.realContinuousSMulPalomar
  closure (convexHull ℝ (quadraticReachable rate p))

omit [DecidableEq G] [DecidableEq I] in
theorem qDirection_of_fderiv {rate : ℝ} {p : Params I G} {L : Params I G →L[ℝ] ℝ}
    (h : HasFDerivAt (quadraticObjective rate) L p) (d : Params I G) :
    L d = qDirection rate p d := by
  have hl : HasDerivAt (fun t : ℝ => p+t • d) d 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add p
  have h' : HasFDerivAt (quadraticObjective rate) L (p+(0:ℝ) • d) := by simpa using h
  have he : HasDerivAt (fun t : ℝ => quadraticObjective rate (p+t • d)) (L d) 0 := by
    simpa only [Function.comp_def] using (h'.comp_hasDerivAt (0:ℝ) hl)
  exact he.unique (hasDerivAt_quadraticObjective rate p d)

omit [DecidableEq G] [DecidableEq I] in
theorem qDirection_of_reachable {rate : ℝ} {p : Params I G} {L : Params I G →L[ℝ] ℝ}
    (h : L ∈ quadraticReachable rate p) (d : Params I G) :
    L d = qDirection rate p d := by
  obtain ⟨x,D,hx,hD,h⟩ := h
  have hl := ((continuous_id.clm_apply continuous_const :
    Continuous (fun M : Params I G →L[ℝ] ℝ => M d)).tendsto L).comp hD
  have hr := ((continuous_qDirection rate d).tendsto p).comp hx
  exact tendsto_nhds_unique
    (hl.congr (fun n => qDirection_of_fderiv (h n) d)) hr

omit [DecidableEq G] [DecidableEq I] in
theorem qDirection_of_clarke {rate : ℝ} {p : Params I G} {L : Params I G →L[ℝ] ℝ}
    (h : L ∈ quadraticClarke rate p) (d : Params I G) :
    L d = qDirection rate p d := by
  let S : Set (Params I G →L[ℝ] ℝ) := {M | M d = qDirection rate p d}
  have hS : quadraticReachable rate p ⊆ S := fun M hM => qDirection_of_reachable hM d
  have hc : Convex ℝ S := by
    intro A hA B hB a b _ _ hab
    change A d = _ at hA
    change B d = _ at hB
    change (a • A+b • B) d = _
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,hA,hB,smul_eq_mul]
    rw [← add_mul,hab,one_mul]
  exact closure_minimal (convexHull_min hS hc)
    (isClosed_eq (continuous_id.clm_apply continuous_const) continuous_const) h

/-- Each component equals the true velocity of the polynomial logit network. -/
theorem qVelocity_of_clarke {rate : ℝ} {p v : Params I G}
    (h : -euclideanCovector v ∈ quadraticClarke rate p) :
    v = qVelocity rate p := by
  apply Prod.ext
  · funext i a
    have hc := qDirection_of_clarke h (coordU i a)
    simp only [ContinuousLinearMap.neg_apply,qDirection,(covector_basis v i a).1,
      (covector_basis p i a).1] at hc
    change v.1 i a = -((2*rate)*p.1 i a+quadraticDataPartial p (coordU i a))
    linarith
  · apply Prod.ext
    · funext i a
      have hc := qDirection_of_clarke h (coordV i a)
      simp only [ContinuousLinearMap.neg_apply,qDirection,(covector_basis v i a).2.1,
        (covector_basis p i a).2.1] at hc
      change v.2.1 i a = -((2*rate)*p.2.1 i a+quadraticDataPartial p (coordV i a))
      linarith
    · funext i a
      have hc := qDirection_of_clarke h (coordW i a)
      simp only [ContinuousLinearMap.neg_apply,qDirection,(covector_basis v i a).2.2,
        (covector_basis p i a).2.2] at hc
      change v.2.2 i a = -((2*rate)*p.2.2 i a+quadraticDataPartial p (coordW i a))
      linarith

omit [DecidableEq G] [DecidableEq I] in
/-- Absolute continuity in its integral representation; the derivative
need only satisfy the actual Clarke inclusion almost everywhere. -/
def QuadraticIntegralPath (rate : ℝ) (p v : ℝ → Params I G) : Prop :=
  letI : MeasureTheory.OuterMeasureClass (Measure ℝ) ℝ := MeasureTheory.Measure.instOuterMeasureClass
  ContinuousOn p (Ici 0) ∧
  (∀ t ≥ 0, IntervalIntegrable v volume 0 t ∧
    (∫ u in 0..t, v u) = p t - p 0) ∧
  ∀ᵐ t : ℝ, 0 < t → -euclideanCovector (v t) ∈ quadraticClarke rate (p t)

theorem quadratic_path_of_integral_path {rate : ℝ} {p v : ℝ → Params I G}
    (h : QuadraticIntegralPath rate p v) : QuadraticPath rate p := by
  let W := fun t : ℝ => qVelocity rate (p (max 0 t))
  have hW : Continuous W := (continuous_qVelocity rate).comp
    (h.1.comp_continuous (continuous_const.max continuous_id) fun t => (show (0:ℝ) ≤ max 0 t from le_max_left _ _))
  have hEq : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), v t = W t := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [h.2.2] with t ht ht0
    have hh := qVelocity_of_clarke (ht ht0)
    simpa [W,max_eq_right (mem_Ioi.mp ht0).le] using hh
  have hRep (t : ℝ) (ht : 0 ≤ t) : p t = p 0 + ∫ u in 0..t, W u := by
    have hsubset : uIoc 0 t ⊆ Ioi (0:ℝ) := by
      rw [uIoc_of_le ht]
      exact fun a ha => ha.1
    rw [← intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae_restrict_of_subset hsubset hEq)]
    rw [(h.2.1 t ht).2,add_sub_cancel]
  refine ⟨h.1,fun t ht => ⟨W t,?_,fun d => ?_⟩⟩
  · have hd := intervalIntegral.integral_hasDerivAt_right (a:=0)
      (hW.intervalIntegrable 0 t)
      hW.aestronglyMeasurable.stronglyMeasurableAtFilter hW.continuousAt
    refine (hd.const_add (p 0)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs
    exact hRep s hs.le
  · let F := fun s => (-euclideanCovector (W s)) d
    let H := fun s => qDirection rate (p s) d
    have hF : Continuous F := ((continuous_euclideanDirection d).comp hW).neg
    have hH : ContinuousOn H (Ioi (0:ℝ)) :=
      (continuous_qDirection rate d).continuousOn.comp (h.1.mono Ioi_subset_Ici_self) (mapsTo_univ _ _)
    have hFH : F =ᵐ[volume.restrict (Ioi (0:ℝ))] H := by
      have hIncl : ∀ᵐ s : ℝ ∂volume.restrict (Ioi (0:ℝ)),
          -euclideanCovector (v s) ∈ quadraticClarke rate (p s) := by
        rw [ae_restrict_iff' measurableSet_Ioi]
        exact h.2.2
      filter_upwards [hEq,hIncl] with s hs hi
      change (-euclideanCovector (W s)) d = qDirection rate (p s) d
      rw [← hs]
      exact qDirection_of_clarke hi d
    have hpt : F t = H t :=
      (MeasureTheory.Measure.eqOn_open_of_ae_eq hFH isOpen_Ioi hF.continuousOn hH) ht
    change (-euclideanCovector (W t)) d = qDirection rate (p t) d at hpt
    have heNeg : euclideanCovector (-(W t)) d = (-euclideanCovector (W t)) d := by
      simp [euclideanCovector,neg_smul,Finset.sum_neg_distrib]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [heNeg,hpt]
    exact hasDerivAt_quadraticObjective rate (p t) d

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.qDirection_of_clarke
#print axioms MAIS.O5Regular.quadratic_path_of_integral_path
