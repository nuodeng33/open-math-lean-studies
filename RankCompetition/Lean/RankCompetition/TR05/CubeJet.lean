module

public import RankCompetition.TR05.Axis
public import RankCompetition.TR05.SpanLimit
public import RankCompetition.TR05.Confluent

/-!
Tangent at the origin with three active components of velocity,
together with fixed corner tangents at selected vertices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Binary

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Growth
variable {d k j : ℕ}

open RankCompetition.TR05.Confluence
variable (a b c : Fin d) (base : Fin k → Row d)

abbrev Jet (d : ℕ) := Coeff d × Position d
abbrev Marked (d k : ℕ) := Jet d × (Fin k → Coeff d)

def jet (v : Position d) : Jet d →ₗ[ℝ] Ambient d :=
  (tang (cube d) 0).coprod (polar (cube d) 0 v)

def velocity (t : ℝ) : Position d := axis a + t • axis b + t^2 • axis c

def frame (t : ℝ) : Marked d k →ₗ[ℝ] Ambient d :=
  (jet (velocity a b c t)).coprod (assemble (tang (cube d)) (point ∘ base))

theorem origin_mem (t : ℝ) (z : Coeff d) :
    tang (cube d) 0 z ∈ (frame a b c base t).range :=
  ⟨((z,0),0),by simp [frame,jet]⟩

theorem base_mem (t : ℝ) (i : Fin k) (z : Coeff d) :
    tang (cube d) (point (base i)) z ∈ (frame a b c base t).range := by
  obtain ⟨u,hu⟩ := block_mem (tang (cube d)) (point ∘ base) i z
  exact ⟨(0,u),by simp [frame,hu]⟩

theorem polar_mem (t : ℝ) (i : Fin d) :
    (cross a i + t • cross b i + t^2 • cross c i) ∈ (frame a b c base t).range := by
  refine ⟨((0,axis i),0),?_⟩
  simp only [frame,jet,LinearMap.coprod_apply,map_zero,zero_add,add_zero]
  ext s
  simp only [polar,LinearMap.coe_mk,AddHom.coe_mk,cross,velocity,Chart.hess,Chart.dd,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,← mul_sum,
    mul_assoc]

theorem corner_mem (t : ℝ) (i : Fin k) :
    corner (base i) ∈ (frame a b c base t).range := by
  simpa [corner,tang] using base_mem a b c base t i (1,0)

theorem near_corner {s : Row d} (t : ℝ) (i : Fin k) (j : Fin d)
    (h : ∀ q ≠ j, q ∈ s ↔ q ∈ base i) : corner s ∈ (frame a b c base t).range := by
  let y := point (base i)
  let z := point s j - y j
  have he : point s = y + step j z := by
    ext q
    by_cases eq : q=j
    · simp [step,eq,z]
    simp [y,point,h q eq,step,eq]
  rw [corner,he,change]
  simpa [tang,y] using base_mem a b c base t i (1,step j z)

end RankCompetition.TR05.Binary
