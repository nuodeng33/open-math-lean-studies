import KSFullPolarClass
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Constructions.Pi

namespace KSTorus
open MeasureTheory Filter Set TopologicalSpace
noncomputable section
variable {N : Type*} [Fintype N]

def domain (N : Type*) [Fintype N] : PositiveCompacts (T N) :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

def haar (N : Type*) [Fintype N] : Measure (T N) := Measure.addHaarMeasure (domain N)

instance probability : IsProbabilityMeasure (haar N) :=
  ⟨Measure.addHaarMeasure_self (K₀:=domain N)⟩

instance invariant : (haar N).IsAddHaarMeasure := by unfold haar; infer_instance

def torLine (v : N → ℝ) (f : C(T N,ℝ)) : C(T N,ℝ) where
  toFun x := ∫ t in (0:ℝ)..1, f (x+proj (t • v))
  continuous_toFun := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have c := localProj (N:=N) |>.continuous
    exact f.continuous.comp (continuous_fst.add (c.comp (continuous_snd.smul continuous_const)))

theorem torLineIntegral (v : N → ℝ) (f : C(T N,ℝ)) :
    ∫ x, torLine v f x ∂haar N = ∫ x, f x ∂haar N := by
  let F := fun (s : ℝ) (x : T N) => f (x+proj (s • v))
  have hc : Continuous (Function.uncurry F) := by
    have c := localProj (N:=N) |>.continuous
    exact f.continuous.comp (continuous_snd.add (c.comp (continuous_fst.smul continuous_const)))
  have hi : Integrable (Function.uncurry F) ((volume.restrict (uIoc (0:ℝ) 1)).prod (haar N)) := by
    rw [←Measure.restrict_univ (μ:=haar N),Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_univ)).mono_set
       (Set.prod_mono uIoc_subset_uIcc subset_rfl)
  have g (s : ℝ) : ∫ x, F s x ∂haar N = ∫ x, f x ∂haar N :=
    integral_add_right_eq_self _ _
  apply (intervalIntegral_integral_swap hi).symm.trans
  simp [g]

def torBox : List (N → ℝ) → C(T N,ℝ) → C(T N,ℝ)
  | [], f => f
  | v::l,f => torLine v (torBox l f)

theorem torBoxIntegral (l : List (N → ℝ)) (f : C(T N,ℝ)) :
    ∫ x, torBox l f x ∂haar N = ∫ x, f x ∂haar N := by
  induction l with
  | nil => rfl
  | cons v l ih => rw [torBox,torLineIntegral,ih]

def unwrap (f : C(T N,ℝ)) : C(N → ℝ,ℝ) :=
  ⟨fun x => f (proj x),f.continuous.comp localProj.continuous⟩

theorem pullAverage (l : List (N → ℝ)) (f : C(T N,ℝ)) :
    unwrap (torBox l f) = box l (unwrap f) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [torBox,box,LinearMap.comp_apply,←ih]
    ext x
    simp [unwrap,torLine,lineApply,map_add]

theorem recognizeMean (l : List (N → ℝ)) (f : C(T N,ℝ)) (c : ℝ)
    (h : ∀ x, box l (unwrap f) x = c) : ∫ x, f x ∂haar N = c := by
  have e (t : T N) : torBox l f t = c := by
    obtain ⟨x,rfl⟩ := lift t
    rw [←pullAverage] at h
    exact h x
  rw [←torBoxIntegral l f]
  simp [e]

end
end KSTorus
