module

public import RankCompetition.TR05.CubeJet

/-!
All three quadratic rows of a triangle can be separated at
nonzero parameter. Other quadratic rows are recovered in the limit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Binary

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Growth
variable {d k j : ℕ}

open RankCompetition.TR05.Confluence Filter
open scoped Topology
variable (a b c : Fin d) (base : Fin k → Row d)

theorem triangular {t : ℝ} (ht : t ≠ 0) :
    cross a b ∈ (frame a b c base t).range ∧ cross a c ∈ (frame a b c base t).range ∧
      cross b c ∈ (frame a b c base t).range := by
  let V := (frame a b c base t).range
  have ha := polar_mem a b c base t a
  have hb := polar_mem a b c base t b
  have hc := polar_mem a b c base t c
  rw [twice,zero_add,flip b a,flip c a] at ha
  rw [twice,smul_zero,add_zero,flip c b] at hb
  rw [twice,smul_zero,add_zero] at hc
  have he : cross a b ∈ V := by
    apply (V.smul_mem_iff (show 2*t ≠ 0 by positivity)).mp
    have h := V.sub_mem (V.add_mem ha (V.smul_mem t hb)) (V.smul_mem (t^2) hc)
    convert h using 1
    module
  refine ⟨he,?_,?_⟩
  · exact (V.smul_mem_iff (pow_ne_zero 2 ht)).mp
      ((V.add_mem_iff_right (V.smul_mem t he)).mp ha)
  exact (V.smul_mem_iff (pow_ne_zero 2 ht)).mp ((V.add_mem_iff_right he).mp hb)

theorem as_constant {v : Ambient d}
    (h : ∀ t : ℝ, t ≠ 0 → v ∈ (frame a b c base t).range) :
    v ∈ attainable (frame a b c base) :=
  ⟨_,tendsto_const_nhds,by filter_upwards [self_mem_nhdsWithin] with t ht;exact h t ht⟩

theorem leading (i : Fin d) : cross a i ∈ attainable (frame a b c base) := by
  refine ⟨fun t : ℝ => cross a i + t • cross b i + t^2 • cross c i,?_,
    Eventually.of_forall fun t => polar_mem a b c base t i⟩
  have h : Continuous (fun t : ℝ => cross a i + t • cross b i + t^2 • cross c i) := by fun_prop
  simpa using tendsto_nhdsWithin_of_tendsto_nhds (s:={0}ᶜ) (h.tendsto 0)

theorem secondary (i : Fin d)
    (h : ∀ t, cross a i ∈ (frame a b c base t).range) :
    cross b i ∈ attainable (frame a b c base) := by
  refine ⟨fun t : ℝ => cross b i + t • cross c i,?_,?_⟩
  · have hc : Continuous (fun t : ℝ => cross b i + t • cross c i) := by fun_prop
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s:={0}ᶜ) (hc.tendsto 0)
  filter_upwards [self_mem_nhdsWithin] with t ht
  let V := (frame a b c base t).range
  apply (V.smul_mem_iff (show t ≠ 0 from ht)).mp
  have he := V.sub_mem (polar_mem a b c base t i) (h t)
  convert he using 1
  module

end RankCompetition.TR05.Binary
