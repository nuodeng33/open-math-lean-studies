module

public import ARealIndex.SphereFourCover

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric Set Filter Topology
noncomputable section
variable (d : Input ℝ)

private theorem finite_uniform_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i∈s, 0<f i) : ∃ r>0, ∀ i∈s, r≤f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨r,hr,H⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hfi := hf i (Finset.mem_insert_self i s)
    refine ⟨min r (f i),lt_min hr hfi,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (H j hj)

theorem sphere_end_crossings (h : d.General) (sg : ℝ) (hsg : sg^2=1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ z, z≠0 → |z|<δ → near d z →
      ({v : ℝ × ℝ | v∈unitCircle ∧ circleRad d sg v z=0}:Set (ℝ × ℝ)).ncard=4 ∧
      ∀ θ : ℝ, radial (sphereF d sg) θ z=0 →
        0<dx (radial (sphereF d sg)) θ z*dx (sphereF d sg) θ z := by
  let v := boundaryCenters d sg
  have hvinj : Function.Injective v := centers_inj d h sg hsg
  let rad : Fin 4 × Fin 4 → ℝ := fun p =>
    if p.1=p.2 then 1 else dist (v p.1) (v p.2)/3
  have hrad (p : Fin 4 × Fin 4) : 0<rad p := by
    unfold rad
    split
    · norm_num
    · rename_i hn
      exact div_pos (dist_pos.mpr (fun hz=>hn (hvinj hz))) (by norm_num)
  obtain ⟨ρ,hρ,Hρ⟩ := finite_uniform_pos Finset.univ rad (fun i _ => hrad i)
  have hsep (i j : Fin 4) (hne : i≠j) : 3*ρ≤dist (v i) (v j) := by
    have hh := Hρ (i,j) (Finset.mem_univ _)
    change ρ≤(if i=j then 1 else dist (v i) (v j)/3) at hh
    rw [ite_eq_right hne] at hh
    linarith
  choose O δ H using fun i : Fin 4 => center_patch d h sg hsg i ρ hρ
  let U := ⋃ i, O i
  have hU : IsOpen U := isOpen_iUnion fun i => (H i).1
  have hUroot (w : ℝ × ℝ) (hw : w∈unitCircle) (hz : circleRad d sg w 0=0) : w∈U := by
    have hh : w∈{v : ℝ × ℝ | v∈unitCircle ∧ circleRad d sg v 0=0} := ⟨hw,hz⟩
    rw [center_set d h sg hsg] at hh
    obtain ⟨i,hi⟩ := hh
    exact mem_iUnion.mpr ⟨i,hi ▸ (H i).2.1⟩
  obtain ⟨δ₀,hδ₀,H₀⟩ := circle_exclusion d sg U hU hUroot
  obtain ⟨δ₁,hδ₁,H₁⟩ := finite_uniform_pos Finset.univ δ (fun i _ => (H i).2.2.2.1)
  refine ⟨min δ₀ δ₁,lt_min hδ₀ hδ₁,?_⟩
  intro z hz hsmall hnear
  have hs0 := hsmall.trans_le (min_le_left δ₀ δ₁)
  have hs1 := hsmall.trans_le (min_le_right δ₀ δ₁)
  have hh (i : Fin 4) := (H i).2.2.2.2 z hz (hs1.trans_le (H₁ i (Finset.mem_univ _))) hnear
  choose root hroot hunique using fun i => (hh i).1
  have hrootinj : Function.Injective root := by
    intro i j he
    by_contra hn
    have hdist1 := (H i).2.2.1 ⟨(hroot i).2.1,(hroot i).1⟩
    have hdist2 := (H j).2.2.1 ⟨(hroot j).2.1,(hroot j).1⟩
    have h1 : dist (v i) (root i)<ρ := by rw [dist_comm]; exact hdist1
    have h2 : dist (root i) (v j)<ρ := by rw [he]; exact hdist2
    have htri := dist_triangle (v i) (root i) (v j)
    linarith [hsep i j hn]
  have hset : {w : ℝ × ℝ | w∈unitCircle ∧ circleRad d sg w z=0}=Set.range root := by
    ext w
    constructor
    · rintro ⟨hw,hwz⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp (H₀ z hs0 w hw hwz)
      exact ⟨i,(hunique i w ⟨hw,hi,hwz⟩).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨(hroot i).1,(hroot i).2.2⟩
  refine ⟨?_,?_⟩
  · rw [hset,Set.ncard_range_of_injective hrootinj]
    norm_num
  · intro θ hzero
    have hm : circlePoint θ∈U := H₀ z hs0 _ (circlePoint_mem θ) (by rwa [circle_angle_radial])
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact (hh i).2 θ hi hzero

theorem sphere_four_radial (h : d.General) (sg : ℝ) (hsg : sg^2=1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ z, z≠0 → |z|<δ → near d z →
      ({v : ℝ × ℝ | v.1^2+v.2^2=1 ∧ circleRad d sg v z=0}:Set (ℝ × ℝ)).ncard=4 := by
  obtain ⟨δ,hδ,H⟩ := sphere_end_crossings d h sg hsg
  exact ⟨δ,hδ,fun z hz hs hn => (H z hz hs hn).1⟩

theorem sphere_all_crossings (h : d.General) (sg : ℝ) (hsg : sg^2=1) :
    ∃ δ : ℝ, 0<δ ∧ ∀ θ z, z≠0 → |z|<δ → near d z →
      radial (sphereF d sg) θ z=0 →
        0<dx (radial (sphereF d sg)) θ z*dx (sphereF d sg) θ z := by
  obtain ⟨δ,hδ,H⟩ := sphere_end_crossings d h sg hsg
  exact ⟨δ,hδ,fun θ z hz hs hn => (H z hz hs hn).2 θ⟩

end
end MultiplicationBudget.ARealIndex.Sphere
