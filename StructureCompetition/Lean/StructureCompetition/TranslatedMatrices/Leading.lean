module

public import StructureCompetition.TranslatedMatrices.Translation

/-! Leading degrees of an arbitrary subspace of the coefficient space. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

def Leads (x : Vec n) (i : Fin n) := x i = 1 ∧ ∀ j > i, x j = 0

def pivots (W : Space n) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ x ∈ W, Leads x i

abbrev Index (W : Space n) := ↥(pivots W)

variable {W : Space n} {v : Vec n} {i : Fin n}

lemma pivot_iff : i ∈ pivots W ↔ ∃ x ∈ W, Leads x i := by
  simp [pivots]

lemma leading_pivot (hv : v ∈ W) (hi : v i ≠ 0) (ht : ∀ j > i, v j = 0) :
    i ∈ pivots W := by
  refine pivot_iff.mpr ⟨(v i)⁻¹ • v,W.smul_mem _ hv,?_,?_⟩
  · exact inv_mul_cancel₀ hi
  intro j hj
  simp [ht j hj]

lemma pivot_above (hv : v ∈ W) (hi : v i ≠ 0) :
    ∃ j : Index W, i ≤ j.val ∧ v j.val ≠ 0 := by
  let T := Finset.univ.filter fun j => v j ≠ 0
  have hit : i ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  obtain ⟨j,hj,hh⟩ := Finset.exists_max_image T id ⟨i,hit⟩
  have hn := (Finset.mem_filter.mp hj).2
  have ht (k) (hk : j < k) : v k = 0 := by
    by_contra h
    exact hk.not_ge (hh k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  exact ⟨⟨j,leading_pivot hv hn ht⟩,hh i hit,hn⟩

def readRows (W : Space n) : W →ₗ[ℝ] (Index W → ℝ) where
  toFun x i := x.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem read_injective (W : Space n) : Function.Injective (readRows W) := by
  intro x y h
  apply Subtype.ext
  funext i
  by_contra hi
  obtain ⟨j,_,hj⟩ := pivot_above (W.sub_mem x.property y.property)
    (show (x.val-y.val) i ≠ 0 from sub_ne_zero.mpr hi)
  exact hj (sub_eq_zero.mpr (congrFun h j))

theorem read_surjective (W : Space n) : Function.Surjective (readRows W) := by
  intro y
  suffices h : ∀ k : ℕ, ∀ x : W, (∀ j : Index W, k ≤ j.val.val → x.val j.val = y j) →
      ∃ z, readRows W z = y from
    h n 0 (fun j hj => (j.val.isLt.not_ge hj).elim)
  intro k
  induction k with
  | zero => exact fun x h => ⟨x,funext fun j => h j (Nat.zero_le _)⟩
  | succ k ih =>
    intro x h
    by_cases hk : ∃ i : Index W, i.val.val = k
    · obtain ⟨i,rfl⟩ := hk
      obtain ⟨w,hw,h₁,h₂⟩ := pivot_iff.mp i.property
      refine ih ⟨x.val + (y i - x.val i.val) • w,
        W.add_mem x.property (W.smul_mem _ hw)⟩ ?_
      intro j hj
      rcases hj.eq_or_lt with he|he
      · have hi : i = j := Subtype.ext (Fin.ext he)
        subst j
        simp [h₁]
      have ht : i.val < j.val := he
      simp [h₂ _ ht,h j he]
    exact ih x fun j hj => h j (lt_of_le_of_ne hj (fun eq => hk ⟨j,eq.symm⟩))

def readEquiv (W : Space n) : W ≃ₗ[ℝ] (Index W → ℝ) :=
  LinearEquiv.ofBijective (readRows W) ⟨read_injective _,read_surjective _⟩

theorem pivot_card (W : Space n) : (pivots W).card = finrank ℝ W := by
  simpa [Index] using (readEquiv W).finrank_eq.symm

end

end StructureCompetition.TranslatedMatrices
