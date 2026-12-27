module

public import LogRank.MaskCriterion

/-!
Any one binary function in a space can be used to compare the
dimensions on the two pieces. Only the second piece pays one
extra degree.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BinaryGrowth

open ProductGrowth Matrix Module
variable {X A B : Type} [Fintype X] [Fintype A] [Fintype B] {V : Space X}

omit [Fintype A] in
theorem cut_dim (S : Space X) (l : A → X) :
    dim (pull l S) + dim (S ⊓ LinearMap.ker (pullAlg l).toLinearMap) = dim S := by
  let L := (pullAlg l).toLinearMap
  have he := (L.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← S.finrank_map_subtype_eq,
    Submodule.map_comap_subtype] at he
  exact he

omit [Fintype A] in
theorem cost_cut (l : A → X) (r : B → X) {v : X → ℝ} (hv : v ∈ V)
    (hl : ∀ x, v (l x) = 0) (hr : ∀ y, v (r y) = 1) (d : ℕ) :
    dim ((pull l V)^(d+1)) + dim ((pull r V)^d) ≤ dim (V^(d+1)) := by
  rw [← pull_pow,← pull_pow]
  let K := V^(d+1) ⊓ LinearMap.ker (pullAlg l).toLinearMap
  have hx : pull r (V^d) ≤ pull r K := by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨v*w,⟨?_,?_⟩,?_⟩
    · rw [pow_succ']
      exact Submodule.mul_mem_mul hv hw
    · apply LinearMap.mem_ker.mpr
      funext x
      change v (l x) * w (l x) = 0
      rw [hl,zero_mul]
    funext y
    change v (r y) * w (r y) = w (r y)
    rw [hr,one_mul]
  exact (Nat.add_le_add_left ((ProductGrowth.mono hx).trans (dim_pull _ _)) _).trans_eq
    (cut_dim _ _)

def Binary (V : Space X) : Prop :=
  ∀ x x' : X, x ≠ x' → ∃ v ∈ V, v x = 0 ∧ v x' = 1 ∧ ∀ z, v z = 0 ∨ v z = 1

omit [Fintype X] [Fintype A] in
theorem Binary.restrict (h : Binary V) {l : A → X} (hl : Function.Injective l) :
    Binary (pull l V) := by
  intro x x' he
  obtain ⟨v,hv,h₁,h₂,h₃⟩ := h _ _ (hl.ne he)
  exact ⟨v ∘ l,⟨v,hv,rfl⟩,h₁,h₂,fun z => h₃ _⟩

end LogRank.BinaryGrowth
