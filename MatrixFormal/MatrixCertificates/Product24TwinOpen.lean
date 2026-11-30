import MatrixCertificates.Product24TwinSplit
import MatrixCertificates.Product24TwinConjugate

/-! Both real parameterizations of the scaled product24 chart are locally open
at their certified origins, also after restricting the offsets to a neighborhood of zero. -/
namespace MultiplicationBudget.Product24Twins
open Chart Filter Topology
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

open private MultiplicationBudget.Rank32.lift_det from MatrixCertificates.MultiplicationRank32Model
open private MultiplicationBudget.Chart.surj_of_det_ne from MatrixCertificates.MultiplicationLocal

/-- The two raw weights with the same active index move together. -/
def weightDirection (i : Fin 35) : R33 →L[ℝ] ℝ :=
  match activeIndex i with
  | none => 0
  | some j => ContinuousLinearMap.proj j

def perturbedWeights (t : Bool) (z : R33) (i : Fin 35) : ℝ :=
  (num t i : ℝ) + weightDirection i z

/-- Evaluations in the integer-scaled sample coordinates of the rank certificate. -/
def scaledSamples (t : Bool) (z : R33) (i : Fin 33) : ℝ :=
  scaled t 16 (perturbedWeights t z) (evalIndex i : ℝ)

@[simp] theorem perturbedWeights_zero (t : Bool) (i : Fin 35) :
    perturbedWeights t 0 i = (num t i : ℝ) := by simp [perturbedWeights]

@[fun_prop] theorem continuous_perturbedWeight (t : Bool) (i : Fin 35) :
    Continuous (fun z => perturbedWeights t z i) :=
  continuous_const.add (weightDirection i).continuous

@[simp] theorem scaledSamples_zero (t : Bool) (i : Fin 33) :
    scaledSamples t 0 i = scaled t (16 : ℝ) (fun j => (num t j : ℝ)) (evalIndex i : ℝ) := by
  simp [scaledSamples,show perturbedWeights t 0 = fun j => (num t j : ℝ) from funext (perturbedWeights_zero t)]

private theorem direction_single (i : Fin 35) (j : Fin 33) :
    weightDirection i (Pi.single j 1) = if activeIndex i = some j then 1 else 0 := by
  cases h : activeIndex i with
  | none => simp [weightDirection,h]
  | some k =>
    by_cases e : k=j
    · subst k; simp [weightDirection,h]
    · simp [weightDirection,h,e]

private def parameterGerm (t : Bool) (i : Fin 35) : Germ :=
  ⟨fun z => perturbedWeights t z i, weightDirection i, by
    simpa only [zero_add] using
      (hasStrictFDerivAt_const (x:=(0:R33)) ((num t i : ℤ) : ℝ)).add (weightDirection i).hasStrictFDerivAt⟩

private def sampleGerm (t : Bool) (i : Fin 33) : Germ :=
  scaled t (cst 16) (parameterGerm t) (cst (evalIndex i : ℝ))

private theorem sample_value (t : Bool) : germMap (sampleGerm t) = scaledSamples t := by
  funext z i
  exact scaled_map t (fun g : Germ => g.f z) (fun _ _ => rfl) (fun _ _ => rfl) _ _ _

private theorem sample_matrix (t : Bool) :
    LinearMap.toMatrix' (germD (sampleGerm t)).toLinearMap = twinJac t ℝ := by
  ext i j
  have h := scaled_map t (readJet j) (readJet_add j) (readJet_mul j)
    (cst 16) (parameterGerm t) (cst (evalIndex i : ℝ))
  have parameters : readJet j ∘ parameterGerm t = twinJet t ℝ j := by
    funext k
    simp [readJet,parameterGerm,twinJet,direction_single,Function.comp_apply]
  rw [parameters] at h
  have unit : (fun k : Fin 33 => if k=j then (1:ℝ) else 0) = Pi.single j 1 := by
    funext k; by_cases e : k=j <;> simp [Pi.single_apply,e]
  rw [LinearMap.toMatrix'_apply,unit]
  exact congrArg Jet.slope h

private theorem image_nhds_of_modular (t : Bool) (hu : IsUnit (twinJac t (ZMod 101)).det) :
    Filter.map (scaledSamples t) (𝓝 0) = 𝓝 (scaledSamples t 0) := by
  have hn : (twinJac t ℝ).det ≠ 0 :=
    MultiplicationBudget.Rank32.lift_det (twinJac t ℤ) (twinJac t ℝ) (twinJac t (ZMod 101))
      (twinJac_map t (Int.castRingHom ℝ)) (twinJac_map t (Int.castRingHom (ZMod 101))) hu
  have hm : (germD (sampleGerm t)).toLinearMap.det = (twinJac t ℝ).det :=
    (LinearMap.det_toMatrix' _).symm.trans (congrArg Matrix.det (sample_matrix t))
  have surj := MultiplicationBudget.Chart.surj_of_det_ne (germD (sampleGerm t)) (fun h => hn (hm.symm.trans h))
  have hd : HasStrictFDerivAt (germMap (sampleGerm t)) (germD (sampleGerm t)) 0 :=
    hasStrictFDerivAt_pi'.mpr fun i => (sampleGerm t i).ok
  rw [← sample_value t]
  exact hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr surj)

/-- Either scaled sample map sends the origin filter onto the target neighborhood filter. -/
theorem scaledSamples_map_nhds (t : Bool) :
    Filter.map (scaledSamples t) (𝓝 0) = 𝓝 (scaledSamples t 0) := by
  apply image_nhds_of_modular
  cases t with
  | false => exact Split.unit
  | true => exact Conjugate.unit

/-- Restricting to any neighborhood of a witness still covers a neighborhood of its output. -/
theorem scaledSamples_image_mem_nhds (t : Bool) {U : Set R33} (hU : U ∈ 𝓝 0) :
    scaledSamples t '' U ∈ 𝓝 (scaledSamples t 0) := by
  rw [← scaledSamples_map_nhds]
  exact Filter.image_mem_map hU

#print axioms scaledSamples_map_nhds
#print axioms scaledSamples_image_mem_nhds
end
end MultiplicationBudget.Product24Twins
