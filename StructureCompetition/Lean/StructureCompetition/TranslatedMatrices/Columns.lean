module

public import StructureCompetition.TranslatedMatrices.Leading

/-! The reduced monic basis and the complementary coordinate projection. -/
@[expose] public section
namespace StructureCompetition.TranslatedMatrices
open Matrix Module Set Topology Filter
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ}

variable {W : Space n}

def column (i : Index W) : Vec n :=
  ((readEquiv W).symm (Pi.single i 1)).val

lemma column_mem (i : Index W) : column i ∈ W :=
  ((readEquiv W).symm (Pi.single i 1)).property

lemma pivot_entry (i j : Index W) :
    column i j.val = if j = i then 1 else 0 := by
  have h := congrFun ((readEquiv W).apply_symm_apply (Pi.single i 1)) j
  exact h.trans (Pi.single_apply _ _ _)

theorem column_leads (i : Index W) : Leads (column i) i.val := by
  refine ⟨by simp [pivot_entry],?_⟩
  intro j hj
  by_contra hn
  obtain ⟨k,hk,he⟩ := pivot_above (column_mem i) hn
  have hki : k ≠ i := fun h => (hj.trans_le hk).ne (congrArg Subtype.val h.symm)
  exact he (by simp [pivot_entry,hki])

def interpolate (W : Space n) (x : Vec n) := ∑ i : Index W, x i.val • column i

lemma interpolate_mem (W : Space n) (x : Vec n) : interpolate W x ∈ W :=
  Submodule.sum_mem W fun i _ => W.smul_mem _ (column_mem i)

lemma interpolate_at (x : Vec n) (i : Index W) : interpolate W x i.val = x i.val := by
  simp [interpolate,Finset.sum_apply,pivot_entry]

theorem interpolate_eq {x : Vec n} (hx : x ∈ W) : interpolate W x = x := by
  have h : (⟨_,interpolate_mem W x⟩ : W) = ⟨x,hx⟩ :=
    read_injective W (funext (fun i => interpolate_at x i))
  exact congrArg Subtype.val h

lemma perp_iff {x : Vec n} : Perp W x ↔ ∀ i : Index W, x ⬝ᵥ column i = 0 := by
  refine ⟨fun h i => h _ (column_mem i),?_⟩
  intro h y hy
  rw [← interpolate_eq hy,interpolate,dotProduct_sum]
  simp [dotProduct_smul,h]

end

end StructureCompetition.TranslatedMatrices
