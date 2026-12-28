module

public import Chapter10RayCounts

/-! Ordinary coefficient directions and a single two-sided radius for all
eleven choices. The inner and outer shape radii and the last 35 intervals
are fixed before the direction sets are selected. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open Marks45 Transition45
noncomputable section

open Set Metric MeasureTheory IsolatedGaps Weights
open scoped Polynomial

/-- A direct reading of the two-box conclusion in ordinary coordinates.
The volume conclusion uses the translated degree-20 inputs of the actual
seven-product representations. -/
theorem printed_boxes (y : Center) :
    ∃ (a b η L A r₀ : ℝ) (t : Fin 11 → ℝ) (Ω : Fin 11 → Set Ambient),
      0 < a ∧ a < b ∧ 0 < η ∧ η < L ∧ 0 < A ∧ 0 < r₀ ∧
      IsCompact (box a η L) ∧ IsCompact (box b η L) ∧
      Transition45.cube a ⊆ interior (Transition45.cube b) ∧ box a η L ⊆ box b η L ∧
      (∀ i : Fin 11,
        let w := fiveTarget + t i • ray
        0 < t i ∧ w 9 = 4 ∧ y.direction (y.put w) = w ∧ y.limiting (y.put w) = w ∧
        IsOpen (Ω i) ∧ (Ω i).Nonempty ∧ y.put w ∈ Ω i ∧
        ∃ δ ε B d e : ℝ, 0 < δ ∧ 0 < ε ∧ 0 < B ∧ 0 < d ∧ 0 < e ∧
          ∀ P ∈ Ω i, ∀ r : ℝ, 0 < |r| → |r| < r₀ →
            BoundedCounts y (box a η L) (box b η L) i.val 10 δ ε B A d e P r) ∧
      ∃ κ ρ e : ℝ, 0 < κ ∧ 0 < ρ ∧ 0 < e ∧ ∀ r : ℝ, 0 < r → r < ρ →
        ∃ U : Set Coefficients, IsOpen U ∧ U.Nonempty ∧ U ⊆ ball y.center45 r ∧
          volume U = ENNReal.ofReal κ * volume (ball y.center45 r) ∧
          ∀ z ∈ U, UniformInputs (make (read45 z)) 10 e A := by
  obtain ⟨b,η,L,_,_,_,h⟩ := eleven_counts_on_ray y
  obtain ⟨a,t,ht,hs⟩ := (h 1 one_pos).exists
  let w := fun i : Fin 11 => fiveTarget + t i • ray
  obtain ⟨ha,hab,hη,hL,sub,hw,δ,ε,hpos,dirs,vol⟩ := hs
  obtain ⟨A,hA,dir⟩ := dirs 1 one_ne_zero
  obtain ⟨V,_,hv⟩ := vol
  have each (i : Fin 11) :
      ∃ σ ρ B d e : ℝ, 0 < σ ∧ 0 < ρ ∧ 0 < B ∧ 0 < d ∧ 0 < e ∧
        ∀ P ∈ ball (y.put (w i)) σ, ∀ r : ℝ, 0 < |r| → |r| < ρ →
          BoundedCounts y (box a η L) (box b η L) i.val 10 (δ i) (ε i) B A d e P r := by
    have hi := dir i
    unfold SignedDirections at hi
    rw [one_smul] at hi
    exact hi
  choose σ ρ B d e hσ hρ hB hd he count using each
  obtain ⟨k,_,hk⟩ := Finset.exists_min_image Finset.univ ρ Finset.univ_nonempty
  refine ⟨a,b,η,L,max A V,ρ k,t,(fun i => ball (y.put (w i)) (σ i)),
    ha,hab,hη,hL,hA.trans_le (le_max_left _ _),hρ k,compact_box _ _ _,compact_box _ _ _,
    (nesting hab η L).1, sub, ?_, ?_⟩
  · intro i
    have hlim := (y.limiting_put (hw i) (u := 1) one_ne_zero).2
    rw [one_smul] at hlim
    refine ⟨(ht i).1,hw i,y.right_inverse (w i),hlim,isOpen_ball,
      ⟨_,mem_ball_self (hσ i)⟩,mem_ball_self (hσ i),δ i,ε i,B i,d i,e i,
      (hpos i).1,(hpos i).2,hB i,hd i,he i,?_⟩
    intro P hP r hr hlt
    exact (count i P hP r hr (hlt.trans_le (hk i (Finset.mem_univ i)))).mono (le_max_left _ _)
  obtain ⟨κ,R,_,_,E,hκ,hR,_,_,hE,volumeSet⟩ := hv (10 : Fin 11)
  refine ⟨κ,R,E,hκ,hR,hE,?_⟩
  intro r hr hlt
  obtain ⟨U,op,ne,inside,measure,hu⟩ := volumeSet r hr hlt
  refine ⟨U,op,ne,inside,measure,?_⟩
  intro z hz
  obtain ⟨P,hP,full⟩ := hu z hz
  rw [hP]
  exact full.second.mono (le_max_right _ _)

#print axioms printed_boxes
end
end StructureCompetition.Physical45.Radial.FiveReduction
