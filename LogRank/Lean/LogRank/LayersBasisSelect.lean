module

public import LogRank.LayersBasisOrder

/-! The same greedy selection gives a basis at every degree cutoff. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Module
open scoped Classical

variable {X : Type} {n : ℕ}

abbrev ListMap (n : ℕ) (X : Type) := Finset (Fin n) → X → ℝ

def earlier (v : ListMap n X) (S : Finset (Fin n)) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ (Set.range fun T : {T // stamp T < stamp S} => v T.val)

def chosen (v : ListMap n X) : Finset (Finset (Fin n)) :=
  univ.filter fun S => v S ∉ earlier v S

def cut (n d : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun S => S.card ≤ d

def generated (v : ListMap n X) (d : ℕ) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ (Set.range fun S : ↥(cut n d) => v S.val)

theorem mem_chosen {v : ListMap n X} {S : Finset (Fin n)} :
    S ∈ chosen v ↔ v S ∉ earlier v S := by simp [chosen]

theorem mem_cut {d : ℕ} {S : Finset (Fin n)} :
    S ∈ cut n d ↔ S.card ≤ d := by simp [cut]

theorem earlier_mem {v : ListMap n X} {S T : Finset (Fin n)}
    (h : stamp T < stamp S) : v T ∈ earlier v S :=
  Submodule.subset_span ⟨⟨T,h⟩,rfl⟩

private theorem independent (v : ListMap n X) (B : Finset (Finset (Fin n)))
    (hB : B ⊆ chosen v) : LinearIndependent ℝ (fun i : ↥B => v i.val) := by
  rw [linearIndependent_iff']
  intro s c he i hi
  by_contra hne
  obtain ⟨a,ha,hm⟩ := exists_max_image (s.filter fun j => c j ≠ 0)
    (fun j => stamp j.val) ⟨i,mem_filter.mpr ⟨hi,hne⟩⟩
  obtain ⟨ha,hca⟩ := mem_filter.mp ha
  apply mem_chosen.mp (hB a.property)
  have hrest : ∑ j ∈ s.erase a, c j • v j.val ∈ earlier v a.val := by
    apply Submodule.sum_mem
    intro j hj
    obtain ⟨hn,hj⟩ := mem_erase.mp hj
    by_cases hc : c j = 0
    · rw [hc,zero_smul]
      exact Submodule.zero_mem _
    have ht : stamp j.val < stamp a.val :=
      lt_of_le_of_ne (hm j (mem_filter.mpr ⟨hj,hc⟩))
        (fun heq => hn (Subtype.ext (stamp_injective heq)))
    exact Submodule.smul_mem _ _ (earlier_mem ht)
  rw [← sum_erase_add _ _ ha] at he
  have hneg := (earlier v a.val).neg_mem hrest
  rw [eq_neg_of_add_eq_zero_left he,neg_neg] at hneg
  have hmul := (earlier v a.val).smul_mem (c a)⁻¹ hneg
  rwa [inv_smul_smul₀ hca] at hmul

private theorem exhaust (v : ListMap n X) (d : ℕ) :
    generated v d = Submodule.span ℝ
      (Set.range fun S : ↥((chosen v).filter fun T => T.card ≤ d) => v S.val) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨S,hS⟩,rfl⟩
    have hs := mem_cut.mp hS
    change v S ∈ _
    clear hS
    induction S using (measure (stamp (n := n))).wf.induction with
    | h S ih =>
      by_cases hm : v S ∈ earlier v S
      · refine Submodule.span_le.mpr ?_ hm
        rintro _ ⟨⟨T,hT⟩,rfl⟩
        exact ih T hT ((card_le_stamp hT.le).trans hs)
      exact Submodule.subset_span ⟨⟨S,mem_filter.mpr ⟨mem_chosen.mpr hm,hs⟩⟩,rfl⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨S,rfl⟩
  exact Submodule.subset_span ⟨⟨S.val,mem_cut.mpr (mem_filter.mp S.property).2⟩,rfl⟩

theorem generated_dim (v : ListMap n X) (d : ℕ) :
    finrank ℝ (generated v d) = ((chosen v).filter fun S => S.card ≤ d).card := by
  rw [exhaust,finrank_span_eq_card (independent v _ (filter_subset _ _)),Fintype.card_coe]

end LogRank.Layers
