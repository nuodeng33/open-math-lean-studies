module

public import RankCompetition.NR01.CapShape

/-!
Two packet obstructions may force incompatible locations for a single hidden point. The verifier checks both packets and their joint exclusion.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify

open Nine (code test_code code_inj code_lt code_insert)

variable {A H : Family} {U L X Y : Face} {i k : Label}
    {bs : List Chunk} {p w t : ℕ}

theorem overlap (hX : X.card = 5)
    (hu : 4 ≤ (X ∩ U).card) (hv : 4 ≤ (X ∩ Y).card) : 3 ≤ (U ∩ Y).card := by
  have hs := card_union_add_card_inter (X ∩ U) (X ∩ Y)
  have h₁ : ((X ∩ U) ∪ (X ∩ Y)).card ≤ X.card :=
    card_le_card (union_subset inter_subset_left inter_subset_left)
  have h₂ : ((X ∩ U) ∩ (X ∩ Y)).card ≤ (U ∩ Y).card := by
    apply card_le_card
    intro i hi
    exact mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hi).1).2,
      (mem_inter.mp (mem_inter.mp hi).2).2⟩
  omega

theorem names_count (U V : Face) :
    (keys (code U &&& code V)).length = (U ∩ V).card := by
  rw [← code_and,keys_length,decode_code]

theorem unsafe_pair (b : BitRow bs w t) (hX : X.card = 5)
    (hx : X ∈ maskSets p w) (hu : 4 ≤ (X ∩ U).card) (hv : 4 ≤ (X ∩ Y).card) :
    ¬hit t (safe p bs (code U) (code Y)) := by
  unfold safe
  rw [ite_eq_right (show ¬ (keys (code U &&& code Y)).length ≤ 2 by
    rw [names_count]; exact Nat.not_le_of_gt (overlap hX hu hv))]
  intro hh
  apply (hit_minus b.active).mp hh
  refine hit_any.mpr ⟨code X, List.mem_filter.mpr ⟨List.mem_range.mpr (code_lt _),?_⟩,
    (see_iff b p hX).mpr hx⟩
  rw [Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,keys_length,decode_code,
    names_count,names_count,decide_eq_true_eq,decide_eq_true_eq]
  exact ⟨⟨hX,hu⟩,hv⟩

theorem joint_excludes (b : BitRow bs w t) (ha : Frame (maskSets p w))
    (h : Rules39 (maskSets p w) {X}) (u l v g : ℕ) : ¬hit t (joint p bs u l v g) := by
  intro he
  rw [joint,hit_both,hit_both] at he
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := he
  obtain ⟨hu,hu'⟩ := incident b ha h h₁
  obtain ⟨hv,hv'⟩ := incident b ha h h₂
  have hx := h.sub (mem_singleton_self X)
  exact unsafe_pair b (ha.complete _ hx) hx hu hv (by rw [hu',hv']; exact h₃)

end RankCompetition.NR01.Odd.Ten.Verify
