module

public import ARealIndex.SphereAxisPatch
public import ARealIndex.SphereSimplePatch
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric Set Filter Topology
noncomputable section
variable (d : Input ℝ)

def boundaryCenters (sg : ℝ) : Fin 4 → ℝ × ℝ :=
  ![axPlus,axMinus,simplePlus d sg,simpleMinus d sg]

theorem centers_inj (h : d.General) (sg : ℝ) (hsg : sg^2=1) : Function.Injective (boundaryCenters d sg) := by
  have hgap := line_gap_pos d h sg hsg
  obtain ⟨hp,hpl⟩ := chordPoint_spec (lineA d sg) (lineB d) (lineC d) 1 hgap (by norm_num)
  obtain ⟨hm,hml⟩ := chordPoint_spec (lineA d sg) (lineB d) (lineC d) (-1) hgap (by norm_num)
  have hp2 : (simplePlus d sg).2≠0 := chord_nonaxis d h sg hsg _ hp hpl
  have hm2 : (simpleMinus d sg).2≠0 := chord_nonaxis d h sg hsg _ hm hml
  have hpm : simplePlus d sg≠simpleMinus d sg := chord_distinct _ _ _ hgap
  have h1 : axPlus≠axMinus := by intro hz; have H := congrArg Prod.fst hz; norm_num [axPlus,axMinus] at H
  have h2 : axPlus≠simplePlus d sg := fun hz=>hp2 (congrArg Prod.snd hz.symm)
  have h3 : axPlus≠simpleMinus d sg := fun hz=>hm2 (congrArg Prod.snd hz.symm)
  have h4 : axMinus≠simplePlus d sg := fun hz=>hp2 (congrArg Prod.snd hz.symm)
  have h5 : axMinus≠simpleMinus d sg := fun hz=>hm2 (congrArg Prod.snd hz.symm)
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [boundaryCenters,h1,h2,h3,h4,h5,hpm,Ne.symm h1,Ne.symm h2,Ne.symm h3,Ne.symm h4,Ne.symm h5,Ne.symm hpm] at *

theorem center_set (h : d.General) (sg : ℝ) (hsg : sg^2=1) :
    {v : ℝ × ℝ | v∈unitCircle ∧ circleRad d sg v 0=0} = Set.range (boundaryCenters d sg) := by
  have he : {v : ℝ × ℝ | v∈unitCircle ∧ circleRad d sg v 0=0} =
      {v : ℝ × ℝ | v.1^2+v.2^2=1 ∧ boundaryCircleVal d sg v=0} := by
    ext v; simp only [mem_ofPred_eq,unitCircle,circleRad_zero,mul_eq_zero]
    norm_num
  rw [he,boundary_four_set d h sg hsg]
  ext v
  constructor
  · simp only [mem_insert_iff,mem_singleton_iff]
    rintro (rfl|rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [boundaryCenters]

def LocalPatch (sg : ℝ) (v : ℝ × ℝ) (ρ : ℝ) (O : Set (ℝ × ℝ)) (δ : ℝ) : Prop :=
  IsOpen O ∧ v∈O ∧ O∩unitCircle⊆Metric.ball v ρ ∧
  0<δ ∧ ∀ z, z≠0 → |z|<δ → near d z →
    (∃! w : ℝ × ℝ, w∈unitCircle ∧ w∈O ∧ circleRad d sg w z=0) ∧
    ∀ θ, circlePoint θ∈O → radial (sphereF d sg) θ z=0 →
      0<dx (radial (sphereF d sg)) θ z*dx (sphereF d sg) θ z

theorem center_patch (h : d.General) (sg : ℝ) (hsg : sg^2=1) (i : Fin 4) (ρ : ℝ) (hρ : 0<ρ) :
    ∃ O δ, LocalPatch d sg (boundaryCenters d sg i) ρ O δ := by
  fin_cases i
  · obtain ⟨O,ho,hm,hs,δ,hδ,H⟩ := axis_local_complete d h sg 1 ρ hsg (by norm_num) hρ
    exact ⟨O,δ,ho,hm,hs,hδ,H⟩
  · obtain ⟨O,ho,hm,hs,δ,hδ,H⟩ := axis_local_complete d h sg (-1) ρ hsg (by norm_num) hρ
    exact ⟨O,δ,ho,hm,hs,hδ,H⟩
  · obtain ⟨hv,hl⟩ := chordPoint_spec (lineA d sg) (lineB d) (lineC d) 1 (line_gap_pos d h sg hsg) (by norm_num)
    obtain ⟨θ,hθ⟩ := angle_of_unit (simplePlus d sg) hv
    have hL : lineA d sg+lineB d*Real.cos θ+lineC d*Real.sin θ=0 := by
      change lineA d sg+lineB d*(circlePoint θ).1+lineC d*(circlePoint θ).2=0
      rw [hθ]
      exact hl
    obtain ⟨O,ho,hm,hs,δ,hδ,H⟩ := simple_local_complete d h sg θ ρ hsg hρ hL
    rw [hθ] at hm hs
    exact ⟨O,δ,ho,hm,hs,hδ,H⟩
  · obtain ⟨hv,hl⟩ := chordPoint_spec (lineA d sg) (lineB d) (lineC d) (-1) (line_gap_pos d h sg hsg) (by norm_num)
    obtain ⟨θ,hθ⟩ := angle_of_unit (simpleMinus d sg) hv
    have hL : lineA d sg+lineB d*Real.cos θ+lineC d*Real.sin θ=0 := by
      change lineA d sg+lineB d*(circlePoint θ).1+lineC d*(circlePoint θ).2=0
      rw [hθ]
      exact hl
    obtain ⟨O,ho,hm,hs,δ,hδ,H⟩ := simple_local_complete d h sg θ ρ hsg hρ hL
    rw [hθ] at hm hs
    exact ⟨O,δ,ho,hm,hs,hδ,H⟩

end
end MultiplicationBudget.ARealIndex.Sphere
