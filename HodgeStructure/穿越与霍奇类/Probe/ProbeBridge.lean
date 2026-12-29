import ProbeCore

noncomputable section
namespace ThreeTests
open Matrix Set
open scoped Matrix.Norms.Elementwise
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open StructureCompetition

variable {P Q X : Type*} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace X]

def ExactLocal (f : P → X) (S : Set X) (n : ℕ) : Prop :=
  ∃ (U : Fin n → Set X) (s : Fin n → X → P),
       S ⊆ ⋃ i, U i ∧ ∀ i, IsOpen (U i) ∧ ContinuousOn (s i) (U i) ∧
          ∀ x ∈ U i, f (s i x) = x

theorem descend (f : P → X) {q : Q → P} (hq : Continuous q) {S : Set X} {n : ℕ}
    (h : ExactLocal (f ∘ q) S n) : ExactLocal f S n := by
  obtain ⟨U,s,hcov,hs⟩ := h
  exact ⟨U,fun i => q ∘ s i,hcov,fun i =>
    ⟨(hs i).1,hq.comp_continuousOn (hs i).2.1,(hs i).2.2⟩⟩

theorem preserve (f : P → X) (S : Set X) (n : ℕ) :
    ExactLocal (f ∘ universalProj f) S n ↔ ExactLocal f S n := by
  constructor
  · exact descend f (continuous_universalProj f)
  · rintro ⟨U,s,hcov,hs⟩
    refine ⟨U,fun i => universalSection f ∘ s i,hcov,fun i =>
      ⟨(hs i).1,(continuous_universalSection f).comp_continuousOn (hs i).2.1,?_⟩⟩
    intro x hx
    change f ((universalProj f ∘ universalSection f) (s i x)) = _
    rw [universalProj_comp_section]
    exact (hs i).2.2 x hx

theorem samePresentation {a b c : ι} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (w : ι → ℕ) (hw : Function.Injective w)
    {K : Set (Sq ι)} (hK : IsCompact K) (hne : K.Nonempty) (h0 : 0 ∉ K)
    {j : ℕ} (hj : 1 ≤ j) :
    W_M output K j = 0 ∧ W_R (output ∘ universalProj output) K j = 0 ∧
    W_M (output ∘ universalProj output) K j = 0 ∧
    (∀ n, ExactLocal (output ∘ universalProj output) K n ↔ ExactLocal output K n) := by
  obtain ⟨C,_⟩ := onePart hab
  have : Nonempty (ConnectedComponents (stableCore (output (ι:=ι)))) := ⟨C⟩
  have he := (zeroError hab hca hcb w hw hK hne h0 hj).1
  have ha := (@theorem1_simultaneous_minimum (Space ι) (Sq ι) _ _ output this).2.2.2.2.2.2 hK hne
  exact ⟨he,(ha.1 j hj).trans he,(ha.2.1 j hj).trans he,preserve output K⟩

end ThreeTests
