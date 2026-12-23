module

public import StructureCompetition.StableCore.CoreEquivalence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Positive dilations on a cone, including ambient spaces and arbitrary dilation-invariant subsets. -/

@[expose] public section

namespace StructureCompetition.Angular
open Filter Topology Set
noncomputable section

open Real

/-- A radial action with the topology at the vertex controlled by its continuous size. -/
structure Cone (P : Type*) [TopologicalSpace P] where
  vertex : P
  size : P → ℝ
  radius : ℝ → P → P
  size_continuous : Continuous size
  continuous : Continuous (fun u : ℝ × P => radius u.1 u.2)
  small : ∀ U∈𝓝 vertex, ∃ a : ℝ, 0<a ∧ ∀ x, size x<a → x∈U
  size_scale : ∀ t : ℝ, 0≤t → ∀ x, size (radius t x)=t*size x
  zero : ∀ x, radius 0 x=vertex
  one : ∀ x, radius 1 x=x

variable {P E F : Type*} [TopologicalSpace P]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

def ambient (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Cone E where
  vertex := 0
  size := norm
  radius t x := t • x
  size_continuous := continuous_norm
  continuous := continuous_fst.smul continuous_snd
  small U hu := by
    obtain ⟨a,ha,h⟩ := Metric.mem_nhds_iff.mp hu
    exact ⟨a,ha,fun _ hx => h (by rw [Metric.mem_ball,dist_zero_right];exact hx)⟩
  size_scale t ht x := by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  zero := zero_smul ℝ
  one := one_smul ℝ

def subcone (X : Set E) (h0 : (0:E)∈X) (hs : ∀ t : ℝ, 0≤t → ∀ x∈X, t • x∈X) :
    Cone X where
  vertex := ⟨0,h0⟩
  size x := ‖x.val‖
  radius t x := ⟨|t| • x.val,hs _ (abs_nonneg _) _ x.property⟩
  size_continuous := continuous_subtypeVal.norm
  continuous := (continuous_fst.abs.smul
    (continuous_subtypeVal.comp continuous_snd)).subtype_mk _
  small U hu := by
    obtain ⟨a,ha,h⟩ := Metric.mem_nhds_iff.mp hu
    refine ⟨a,ha,fun x hx => h ?_⟩
    change dist x.val (0:E)<a
    rwa [dist_zero_right]
  size_scale t ht x := by
    change ‖|t| • x.val‖=_
    rw [norm_smul,Real.norm_eq_abs,abs_abs,abs_of_nonneg ht]
  zero x := Subtype.ext (by change |(0:ℝ)| • x.val=(0:E);rw [abs_zero,zero_smul])
  one x := Subtype.ext (by change |(1:ℝ)| • x.val=x.val;rw [abs_one,one_smul])

structure Homogeneous (C : Cone P) (d : ℕ) (f : P → F) : Prop where
  degree : 0<d
  scale : ∀ t : ℝ, 0≤t → ∀ x, f (C.radius t x)=t^d • f x

variable {d : ℕ} {C : Cone P} {f : P → F}

theorem Cone.radius_continuous (C : Cone P) (t : ℝ) : Continuous (C.radius t) :=
  C.continuous.comp (continuous_const.prodMk continuous_id)

theorem Homogeneous.vertex (h : Homogeneous C d f) : f C.vertex=0 := by
  have hh := h.scale 0 le_rfl C.vertex
  rwa [C.zero,zero_pow h.degree.ne',zero_smul] at hh

theorem Homogeneous.on_subcone {X : Set E} {g : X → F} (h0 : (0:E)∈X)
    (hs : ∀ t : ℝ, 0≤t → ∀ x∈X, t • x∈X) (hd : 0<d)
    (hg : ∀ t : ℝ, ∀ h : 0≤t, ∀ x : X, g ⟨t • x.val,hs t h _ x.property⟩=t^d • g x) :
    Homogeneous (subcone X h0 hs) d g := by
  refine ⟨hd,fun t ht x => ?_⟩
  rw [←hg t ht x]
  exact congrArg g (Subtype.ext (by change |t| • x.val=t • x.val;rw [abs_of_nonneg ht]))

end
end StructureCompetition.Angular
