import RareStats
import RadialTable
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace Classical
namespace Dictionary.Rare
variable {t l : ℕ}


def datum (x : Event t l) : Space t l := ∑ i ∈ support x, (feature i : Space t l)
def law (t l : ℕ) := (distribution t l).map datum

@[simp] theorem solo (i : Atom t l) :
    datum (.inl i) = (feature i : Space t l) := by simp [datum,support]

theorem packet (g : Fin t) :
    datum (.inr g : Event t l) = joint g := by
  have hi : Function.Injective (partner (l:=l) g) := by
    intro i j h; simpa [partner] using h
  rw [datum,support,Finset.sum_insert (by simp [center,partner]),Finset.sum_image hi.injOn]
  rfl

def label : Event t l → Atom t l
  | .inl i => i
  | .inr g => extra g

theorem radial_data (x : Event t l) :
    direction (datum x) = (feature (label x) : Space t l) := by
  rcases x with i|g
  · simp [label,direction]
  rw [packet,direction,norm_joint]
  change _ = scale l • (joint g : Space t l)
  rw [scale,one_div]

theorem hit (x : Event t l) (hl : 1 ≤ l) :
    datum x = (feature (center:Atom t l) : Space t l) ↔ x = .inl center := by
  refine ⟨fun h => ?_,fun h => by rw [h,solo]⟩
  have hh := radial_data x
  rw [h,direction,unit_norm,inv_one,one_smul] at hh
  have he := feature_inj hl (Subtype.ext hh)
  cases x with
  | inl i => exact congrArg Sum.inl he.symm
  | inr g => simp [label,center,extra] at he

theorem law_prob (ht : 2 ≤ t) (hl : 1 ≤ l) : IsProbabilityMeasure (law t l) := by
  letI := probability ht hl
  exact Measure.isProbabilityMeasure_map (measurable_of_countable datum).aemeasurable

theorem missing (ht : 2 ≤ t) (hl : 1 ≤ l) :
    (law t l).real {y | y ≠ (feature (center:Atom t l) : Space t l)} = 1 - a t l := by
  letI := law_prob ht hl
  let S : Set (Space t l) := {(feature (center:Atom t l) : Space t l)}
  change (law t l).real Sᶜ = _
  rw [measureReal_compl (measurableSet_singleton _),measureReal_univ_eq_one,law,
    Measure.real_def,Measure.map_apply (measurable_of_countable datum) (measurableSet_singleton _)]
  have he : datum ⁻¹' S = {(.inl center : Event t l)} := by
    ext x
    exact hit x hl
  rw [he]
  congr 1
  exact Table.real_point (fun x => (prob_pos ht hl x).le) (.inl center)

theorem population {U : Dict (Space t l) (width t l)} (ht : 2 ≤ t) (hl : 1 ≤ l)
    (hu : Optimal (1/2) (law t l) U) :
    ∃ τ : Equiv.Perm (Fin (width t l)), ∀ j, U (τ j) = truth t l j := by
  letI := probability ht hl
  refine Table.exact_recovery (ν := distribution t l) (X := datum)
    (by norm_num) ((feature_inj hl).comp pos.symm.injective) ?_ ?_ hu
  · intro x _
    exact ⟨pos (label x), by rw [at_pos,radial_data]⟩
  intro j
  obtain ⟨i,rfl⟩ := pos.surjective j
  refine ⟨.inl i,?_,by rw [solo,unit_norm]; norm_num,?_⟩
  · exact (prob_pos ht hl _).trans_eq
      (Table.real_point (fun x => (prob_pos ht hl x).le) (.inl i)).symm
  rw [at_pos,radial_data]; rfl

#print axioms population
#print axioms missing
end Dictionary.Rare
