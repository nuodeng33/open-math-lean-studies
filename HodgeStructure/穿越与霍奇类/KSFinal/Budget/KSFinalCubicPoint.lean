import KSFinalDegreeThree

namespace KSFinal
noncomputable section
namespace Budget
open KSFull KSFinal.Actual KSFinal.Quartic Filter Topology

variable {d : ℚ}


open KSFinal.Forms KSClifford KSClifford.System
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)
variable {E : IntermediateField ℚ ℝ}

theorem one_index (P : Unit → Prop) : (∀ i, P i) ↔ P () :=
  ⟨fun h => h (),fun h i => by cases i; exact h⟩

theorem singleton_maps (F : FamilyData (fun _ : Unit => E) d) :
    F.maps = periodMaps d (F.x ()) (F.y ()) := by
  unfold FamilyData.maps periodMaps
  congr 1
  ext A
  simp only [FamilyData.letters,periodLetters,Set.mem_ofPred_eq,one_index]

theorem singleton_products (F : FamilyData (fun _ : Unit => E) d) :
    F.products = generatedByTwo d (F.x ()) (F.y ()) := by
  unfold FamilyData.products generatedByTwo
  simp only [one_index]

def cubicPeriod (d : ℚ) (x y : Fin 8 → ℝ) :=
    (vDot ℝ d x x=1 ∧ vDot ℝ d y y=1 ∧ vDot ℝ d x y=0) ∧
    ((periodV ℝ d x y)*(periodV ℝ d x y) = -1 ∧
      ∃ P : QMat, KSEnergy.Polar (periodV ℝ d x y) (base ℝ P)) ∧
    Pure₄ (complexMat (periodV ℝ d x y)) (fun i j k l => (observedQ i j k l : ℂ)) ∧
    Pure₄ (complexMat (periodV ℝ d x y)) (fun i j k l => (zL ℚ i j k l : ℂ)) ∧
    (∀ ω ∈ generatedByTwo d x y, certificate ω=0) ∧
    observedQ ∉ generatedByTwo d x y ∧ zL ℚ ∉ generatedByTwo d x y ∧
    (∀ e : ℚ, 0≤e → ((∃ A∈periodMaps d x y, euclidean.within A (wanted d) e) ↔ (2:ℚ)⁻¹≤e)) ∧
    (∃ U∈periodMaps d x y, ∃ V∈periodMaps d x y, wanted d=U*(read observedQ+V)) ∧
    (∃ v : Vec8, v ≠ 0 ∧ intertwines ℝ d x y (vecQ d v) ∧ ¬universal ℝ d (vecQ d v))

theorem single_cubic (hd : 0 < d) [FiniteDimensional ℚ E] (he : Module.finrank ℚ E = 3) :
    ∃ x y : Fin 8 → ℝ, (∀ i, x i∈E ∧ y i∈E) ∧ cubicPeriod d x y := by
  let K := fun _ : Unit => E
  have hn : ∑ i, Module.finrank ℚ (K i) = 3 := by simp [K,he]
  obtain ⟨F,hF⟩ := (three_not_four K hd hn).1
  have hl : Module.finrank ℚ (Bundle K) < 4 := by
    rw [show Module.finrank ℚ (Bundle K) = ∑ i, Module.finrank ℚ (K i) from
      Module.finrank_pi_fintype ℚ,hn]
    decide
  obtain ⟨v,hv,hv₁,hv₂⟩ := F.obstruction hd.ne' hl
  obtain ⟨hp,hx,hy⟩ := F.polarized hd ()
  rw [FamilyData.sharp,singleton_maps,singleton_products] at hF
  obtain ⟨ha,hb,hc,h₁,h₂⟩ := hF
  exact ⟨F.x (),F.y (),fun i => ⟨F.left _ i,F.right _ i⟩,
    ⟨F.norm_left _,F.norm_right _,F.orthogonal _⟩,hp,hx,hy,ha,hb,hc,h₁,h₂,v,hv,hv₁ (),hv₂⟩

theorem genuine_cubic (hd : 0 < d) :
    ∃ t : ℝ, t^3=2 ∧
      let E := IntermediateField.adjoin ℚ ({t} : Set ℝ)
      Module.finrank ℚ E=3 ∧
      ∃ x y : Fin 8 → ℝ, (∀ i, x i∈E ∧ y i∈E) ∧ cubicPeriod d x y := by
  obtain ⟨t,ht⟩ := cube_exists
  have hf : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({t} : Set ℝ)) :=
    Module.finite_of_finrank_pos (by rw [simple_cube ht];decide)
  exact ⟨t,ht,simple_cube ht,single_cubic hd (simple_cube ht)⟩

end Budget
end
end KSFinal
