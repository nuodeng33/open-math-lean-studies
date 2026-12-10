import MAISStationaryValues
import MAISO51Threshold

/-!
# O51: finiteness of the guarded stationary value lists

Evaluation of the chamber polynomials uses the same corner masks as the
physical phase proof. The algebraic result applies before taking the guards.
-/

open Set MvPolynomial
open MAIS.O51Candidates MAIS.O51Phase MAIS.O51Threshold
open MAIS.O51Moments (MixedChart)

namespace MAIS.O51FiniteValues

noncomputable section

private abbrev ChartPolynomial := MvPolynomial (Fin 3) ℝ

private def coordinates (x : MixedChart) (i : Fin 3) : ℝ :=
  if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2

/-- The (i)-th coordinate vector of a mixed chart. -/
def axis (i : Fin 3) : MixedChart :=
  (if i = 0 then 1 else 0, if i = 1 then 1 else 0, if i = 2 then 1 else 0)

private def evalChart (P : ChartPolynomial) (x : MixedChart) : ℝ :=
  aeval (coordinates x) P

private theorem coordinates_line (x : MixedChart) (i : Fin 3) (t : ℝ) :
    coordinates (x + t • axis i) =
      fun j => coordinates x j + t * (if j = i then 1 else 0) := by
  funext j
  fin_cases i <;> fin_cases j <;> simp [coordinates, axis, smul_eq_mul]

private theorem affine_aeval_hasDerivAt {R ι : Type*} [CommRing R] [Algebra R ℝ]
    [DecidableEq ι] (v : ι → ℝ) (i : ι) (P : MvPolynomial ι R) :
    HasDerivAt (fun t : ℝ => aeval (fun j => v j + t*(if j = i then 1 else 0)) P)
      (aeval v (pderiv i P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    simpa only [aeval_C, pderiv_C, map_zero] using
      (hasDerivAt_const (0 : ℝ) (algebraMap R ℝ r))
  | add P Q hP hQ => simpa only [map_add] using hP.add hQ
  | mul_X P j hP =>
    have hj : HasDerivAt (fun t : ℝ => v j+t*(if j = i then 1 else 0))
        (if j = i then 1 else 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (if j = i then 1 else 0)).const_add (v j)
    convert hP.mul hj using 1
    · funext t
      exact map_mul _ _ _ |>.trans (congrArg (_ * ·) (aeval_X _ j))
    · by_cases hji : j = i <;> simp [pderiv_X, hji, add_comm, mul_comm]

private theorem polynomial_differentiable {R ι : Type*} [CommRing R] [Algebra R ℝ]
    (v : MixedChart → ι → ℝ) (hv : ∀ j, Differentiable ℝ (fun x => v x j))
    (P : MvPolynomial ι R) : Differentiable ℝ (fun x => aeval (v x) P) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    have h : (fun x => aeval (v x) (C r)) = fun _ => algebraMap R ℝ r := funext fun _ => by simp
    rw [h]
    exact differentiable_const _
  | add P Q hP hQ =>
    have h : (fun x => aeval (v x) (P+Q)) =
        (fun x => aeval (v x) P) + (fun x => aeval (v x) Q) := funext fun _ => map_add _ _ _
    rw [h]
    exact hP.add hQ
  | mul_X P j hP =>
    have h : (fun x => aeval (v x) (P * X j)) = (fun x => aeval (v x) P) * fun x => v x j := by
      funext x
      simp
    rw [h]
    exact hP.mul (hv j)

private theorem polynomial_fderiv_axis {R ι : Type*} [CommRing R] [Algebra R ℝ] [DecidableEq ι]
    (v : MixedChart → ι → ℝ) (hv : ∀ j, Differentiable ℝ (fun x => v x j))
    (indices : Fin 3 → ι)
    (hvLine : ∀ x i t, v (x + t • axis i) = fun j => v x j + t * (if j = indices i then 1 else 0))
    (P : MvPolynomial ι R) (x : MixedChart) (i : Fin 3) :
    fderiv ℝ (fun y => aeval (v y) P) x (axis i) = aeval (v x) (pderiv (indices i) P) := by
  have hline : HasDerivAt (fun t : ℝ => x+t • axis i) (axis i) 0 := by
    simpa only [zero_add, one_smul] using
      (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const (axis i))
  have h := (polynomial_differentiable v hv P x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
    (by simp)
  have h' : HasDerivAt (fun t : ℝ => aeval (v (x+t • axis i)) P)
      (aeval (v x) (pderiv (indices i) P)) 0 := by
    simp_rw [hvLine]
    exact affine_aeval_hasDerivAt (v x) (indices i) P
  exact h.unique h'

private theorem evalChart_fderiv_axis (P : ChartPolynomial) (x : MixedChart) (i : Fin 3) :
    fderiv ℝ (evalChart P) x (axis i) = aeval (coordinates x) (pderiv i P) :=
  polynomial_fderiv_axis coordinates (fun j => by fin_cases j <;> simp [coordinates])
    id coordinates_line P x i

/-- The ambient stationary-ratio condition equals the three polynomial
partial equations. The coordinate evaluation may also contain fixed
parameters, provided the three chart coordinates vary along the axes. -/
theorem stationaryRatio_iff_partialEvaluation {R ι : Type*} [CommRing R] [Algebra R ℝ]
    [DecidableEq ι] (v : MixedChart → ι → ℝ)
    (hv : ∀ j, Differentiable ℝ (fun x => v x j)) (indices : Fin 3 → ι)
    (hvLine : ∀ x i t, v (x + t • axis i) = fun j => v x j + t * (if j = indices i then 1 else 0))
    (N D : MvPolynomial ι R) (x : MixedChart) (z : ℝ) :
    StationaryRatio (fun y => aeval (v y) N) (fun y => aeval (v y) D) x z ↔
      0 < aeval (v x) D ∧ aeval (v x) N = z * aeval (v x) D ∧
      ∀ i, aeval (v x) (pderiv (indices i) N) =
        z * aeval (v x) (pderiv (indices i) D) := by
  simp only [StationaryRatio]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  have hn i := polynomial_fderiv_axis v hv indices hvLine N x i
  have hd i := polynomial_fderiv_axis v hv indices hvLine D x i
  constructor
  · intro h i
    simpa only [hn i, hd i, ContinuousLinearMap.smul_apply, smul_eq_mul] using
      congrArg (fun L : MixedChart →L[ℝ] ℝ => L (axis i)) h
  · intro h
    have he (i : Fin 3) :
        fderiv ℝ (fun y => aeval (v y) N) x (axis i) =
          (z • fderiv ℝ (fun y => aeval (v y) D) x) (axis i) := by
      simpa only [hn i, hd i, ContinuousLinearMap.smul_apply, smul_eq_mul] using h i
    apply ContinuousLinearMap.ext
    intro u
    have hu : u = u.1 • axis 0 + u.2.1 • axis 1 + u.2.2 • axis 2 := by
      rcases u with ⟨a,b,c⟩
      simp [axis, smul_eq_mul]
    rw [hu]
    simp only [map_add, map_smul, he]

private theorem finite_stationaryRatios (N D : ChartPolynomial) :
    {z | ∃ x, StationaryRatio (evalChart N) (evalChart D) x z}.Finite := by
  obtain ⟨f, hne, hf⟩ := MAIS.StationaryValues.stationary_values_have_polynomial N D
  refine (f.roots.toFinset.finite_toSet).subset ?_
  rintro z ⟨x, hd, hv, h⟩
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hne).2
  apply hf (coordinates x) z hd.ne' hv
  intro i
  have he := congrArg (fun l : MixedChart →L[ℝ] ℝ => l (axis i)) h
  simpa only [evalChart_fderiv_axis, ContinuousLinearMap.smul_apply, smul_eq_mul] using he

private def chamberPPoly (S I : ℝ) (large : Bool) (j l : Fin 4) : ChartPolynomial :=
  paperChamberP (C S) (C I) large j l (X 0, X 1, X 2)

private def chamberQPoly (S I : ℝ) (large : Bool) (j l : Fin 4) : ChartPolynomial :=
  paperChamberQ (C S) (C I) large j l (X 0, X 1, X 2)

private theorem eval_chamberP (S I : ℝ) (large : Bool) (j l : Fin 4) (x : MixedChart) :
    evalChart (chamberPPoly S I large j l) x = paperChamberP S I large j l x := by
  simpa [evalChart, chamberPPoly, coordinates] using
    map_paperChamberP (aeval (coordinates x)).toRingHom (C S) (C I) large j l (X 0, X 1, X 2)

private theorem eval_chamberQ (S I : ℝ) (large : Bool) (j l : Fin 4) (x : MixedChart) :
    evalChart (chamberQPoly S I large j l) x = paperChamberQ S I large j l x := by
  simpa [evalChart, chamberQPoly, coordinates] using
    map_paperChamberQ (aeval (coordinates x)).toRingHom (C S) (C I) large j l (X 0, X 1, X 2)

private theorem finite_gain_chamber (S I penalty : ℝ) (large : Bool) (j l : Fin 4) :
    {z | ∃ x, StationaryRatio (fun y => (paperChamberP S I large j l y)^2)
      (fun y => 24*y.1*(paperChamberQ S I large j l y+48*penalty*y.1^3)) x z}.Finite := by
  have hn : evalChart ((chamberPPoly S I large j l)^2) =
      fun y => (paperChamberP S I large j l y)^2 := by
    funext y
    rw [evalChart, map_pow, ← evalChart, eval_chamberP]
  have hd : evalChart ((24 : ChartPolynomial)*X 0*(chamberQPoly S I large j l +
      48*C penalty*(X 0)^3)) =
      fun y => 24*y.1*(paperChamberQ S I large j l y+48*penalty*y.1^3) := by
    funext y
    change aeval (coordinates y) _ = _
    simp only [map_mul, map_add, map_pow, map_ofNat, aeval_X, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    rw [← evalChart, eval_chamberQ]
    simp [coordinates]
  rw [← hn, ← hd]
  exact finite_stationaryRatios _ _

private theorem finite_cutoff_chamber (S I K : ℝ) (large : Bool) (j l : Fin 4) :
    {z | ∃ x, StationaryRatio
      (fun y => (paperChamberP S I large j l y)^2-24*K*y.1*paperChamberQ S I large j l y)
      (fun y => 1152*K*y.1^4) x z}.Finite := by
  have hn : evalChart ((chamberPPoly S I large j l)^2 -
      24*C K*X 0*chamberQPoly S I large j l) =
      fun y => (paperChamberP S I large j l y)^2-24*K*y.1*paperChamberQ S I large j l y := by
    funext y
    change aeval (coordinates y) _ = _
    simp only [map_sub, map_mul, map_pow, map_ofNat, aeval_X, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    rw [← evalChart, eval_chamberP, ← evalChart, eval_chamberQ]
    simp [coordinates]
  have hd : evalChart (1152*C K*(X 0)^4) = fun y => 1152*K*y.1^4 := by
    funext y
    simp [evalChart, coordinates]
  rw [← hn, ← hd]
  exact finite_stationaryRatios _ _

/-- Equation (7) gives finitely many guarded gain values for any real inputs,
including parameter choices with nonisolated stationary configurations. -/
theorem paperGainCandidates_finite (S I penalty K : ℝ) :
    (paperGainCandidates S I penalty K).Finite := by
  let C := fun i : Bool × Fin 4 × Fin 4 =>
    {z | ∃ x, StationaryRatio (fun y => (paperChamberP S I i.1 i.2.1 i.2.2 y)^2)
      (fun y => 24*y.1*(paperChamberQ S I i.1 i.2.1 i.2.2 y+48*penalty*y.1^3)) x z}
  have hC : (⋃ i, C i).Finite := Set.finite_iUnion (fun i =>
    finite_gain_chamber S I penalty i.1 i.2.1 i.2.2)
  refine (hC.insert K).subset ?_
  intro z hz
  rcases Set.mem_insert_iff.mp hz with rfl | ⟨x, large, j, l, _, _, _, _, hs⟩
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ (Set.mem_iUnion.2 ⟨(large,j,l), x, hs⟩)

/-- The cutoff candidates in (14) form a finite set, prior to comparing
them to the local endpoint and zero. -/
theorem cutoffCandidates_finite (S I : ℝ) : (cutoffCandidates S I).Finite := by
  let K := constantLoss S I - baseline S I
  let C := fun i : Bool × Fin 4 × Fin 4 =>
    {z | ∃ x, StationaryRatio
      (fun y => (paperChamberP S I i.1 i.2.1 i.2.2 y)^2 -
        24*K*y.1*paperChamberQ S I i.1 i.2.1 i.2.2 y)
      (fun y => 1152*K*y.1^4) x z}
  have hC : (⋃ i, C i).Finite := Set.finite_iUnion (fun i =>
    finite_cutoff_chamber S I K i.1 i.2.1 i.2.2)
  refine hC.subset ?_
  rintro z ⟨_, x, large, j, l, _, _, _, hs⟩
  exact Set.mem_iUnion.2 ⟨(large,j,l), x, hs⟩

/-- Every value in a finite real list has an isolating interval with rational
endpoints. The interval contains the value strictly in its interior. -/
theorem exists_rat_isolating_interval {T : Set ℝ} (hT : T.Finite) {z : ℝ} (hz : z ∈ T) :
    ∃ a b : ℚ, (a : ℝ) < z ∧ z < (b : ℝ) ∧ T ∩ Ioo (a : ℝ) (b : ℝ) = {z} := by
  let U := (T \ {z})ᶜ
  have hU : IsOpen U := (hT.diff : (T \ {z}).Finite).isClosed.isOpen_compl
  have hzU : z ∈ U := by simp [U]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU z hzU
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_self z hδ)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (lt_add_of_pos_right z hδ)
  refine ⟨a, b, ha', hb, Set.Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hy, hyI⟩
    have hyU : y ∈ U := hball (by
      rw [Real.ball_eq_Ioo]
      exact ⟨ha.trans hyI.1, hyI.2.trans hb'⟩)
    by_contra h
    exact hyU ⟨hy, h⟩
  · rintro y (rfl : y = z)
    exact ⟨hz, ha', hb⟩

/-- In particular, the guarded cutoff values admit rational isolating
intervals even when the corresponding spatial stationary sets are infinite. -/
theorem cutoff_value_isolating_interval {S I z : ℝ} (hz : z ∈ cutoffCandidates S I) :
    ∃ a b : ℚ, (a : ℝ) < z ∧ z < (b : ℝ) ∧
      cutoffCandidates S I ∩ Ioo (a : ℝ) (b : ℝ) = {z} :=
  exists_rat_isolating_interval (cutoffCandidates_finite S I) hz

theorem gain_value_isolating_interval {S I penalty K z : ℝ}
    (hz : z ∈ paperGainCandidates S I penalty K) :
    ∃ a b : ℚ, (a : ℝ) < z ∧ z < (b : ℝ) ∧
      paperGainCandidates S I penalty K ∩ Ioo (a : ℝ) (b : ℝ) = {z} :=
  exists_rat_isolating_interval (paperGainCandidates_finite S I penalty K) hz

end

#print axioms MAIS.O51FiniteValues.paperGainCandidates_finite
#print axioms MAIS.O51FiniteValues.cutoffCandidates_finite
#print axioms MAIS.O51FiniteValues.cutoff_value_isolating_interval
#print axioms MAIS.O51FiniteValues.gain_value_isolating_interval
#print axioms MAIS.O51FiniteValues.stationaryRatio_iff_partialEvaluation

end MAIS.O51FiniteValues
