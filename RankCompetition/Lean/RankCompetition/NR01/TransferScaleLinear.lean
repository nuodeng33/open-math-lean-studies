module

public import RankCompetition.NR01.TransferScalePositive

/-! Nonnegative homogeneous linear systems over the real
coefficient field can be solved there while retaining every
zero and every strict positivity constraint of a real solution. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n d : ℕ} {I : Type*}

def solutions (F : I → Profile d →ₗ[ℝ] ℝ) : Flat d where
  carrier := {x | ∀ i, F i x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i
    rw [map_add,hx i,hy i,zero_add]
  smul_mem' := by
    intro a x hx i
    rw [map_smul,hx i,smul_zero]

lemma linear_field (hn : 0 < n) (F : I → Profile d →ₗ[ℝ] ℝ)
    (hf : ∀ i, DefinedForm n (F i)) (x : Profile d)
    (hx : ∀ i, 0 ≤ x i) (hs : ∀ i, F i x = 0) :
    ∃ y, Over n y ∧ (∀ i, Same (x i) (y i)) ∧ ∀ i, F i y = 0 := by
  let D := {i : Fin d // x i = 0}
  let W : Flat d := solutions F ⊓ solutions (fun i : D => LinearMap.proj i.val)
  have hg : Good n W := by
    apply (Good.full n d).restrict hn le_top
    intro y _ hy
    by_cases he : ∀ i, F i y = 0
    · have hz : ¬∀ i : D, y i.val = 0 := fun h => hy ⟨he,h⟩
      push Not at hz
      obtain ⟨i,hi⟩ := hz
      exact ⟨LinearMap.proj i.val,fun _ h => h _,fun _ h => LinearMap.mem_ker.mpr (h.2 i),hi⟩
    push Not at he
    obtain ⟨i,hi⟩ := he
    exact ⟨F i,hf _,fun _ h => LinearMap.mem_ker.mpr (h.1 i),hi⟩
  obtain ⟨y,hy,ht⟩ := hg x ⟨hs,fun i => i.property⟩
  have ha : ∀ᶠ m in atTop, ∀ i, Same (x i) (y m i) := by
    rw [Filter.eventually_all]
    intro i
    rcases (hx i).eq_or_lt with he|hp
    · exact Eventually.of_forall fun m => by
        have hz : y m i = 0 := (hy m).1.2 ⟨i,he.symm⟩
        exact ⟨hz.ge,iff_of_true hz he.symm⟩
    exact ((tendsto_pi_nhds.mp ht i).eventually (Ioi_mem_nhds hp)).mono
      fun _ h => ⟨le_of_lt h,iff_of_false (ne_of_gt h) hp.ne'⟩
  obtain ⟨m,hm⟩ := ha.exists
  exact ⟨y m,(hy m).2,hm,(hy m).1.1⟩

end RankCompetition.NR01.Transfer.Scale
