module

public import RankCompetition.NR01.CapShape

/-!
With all forty positions marked, a four-center packet is forbidden and two distinct three-center packets cannot share a center.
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

theorem found_shared {V G : Face} (hl : L ⊆ U) (hg : G ⊆ V)
    (h : found (code U) (code L) (code V) (code G)) :
    ¬ Disjoint (members U L) (members V G) := by
  obtain ⟨i,hi0,he⟩ := List.any_eq_true.mp h
  obtain ⟨j,hj0,hh⟩ := List.any_eq_true.mp he
  obtain ⟨i,hi,rfl⟩ := keys_iff.mp hi0
  obtain ⟨j,hj,rfl⟩ := keys_iff.mp hj0
  rw [decode_code] at hi hj
  rw [beq_iff_eq,← omit_at (hl hi),← omit_at (hg hj),code_inj.eq_iff] at hh
  exact not_disjoint_iff.mpr ⟨_,mem_image_of_mem (fun i => U.erase i) hi,by
    rw [hh]; exact mem_image_of_mem (fun j => V.erase j) hj⟩

theorem meeting {V G : Face} (b : BitRow bs w t) (ha : Frame (maskSets p w))
    (h : Basic40 (maskSets p w) ∅)
    (hu : U.card = 6) (hl : L ⊆ U) (hv : V.card = 6) (hg : G ⊆ V)
    (hne : code U ≠ code V) (hl' : L.card = 3) (hg' : G.card = 3)
    (hf : found (code U) (code L) (code V) (code G))
    (h₁ : hit t (layer p bs (code U) (code L))) (h₂ : hit t (layer p bs (code V) (code G))) :
    False := by
  have e₁ := block_exact ha hl hu ((layer_spec b hu).mp h₁)
  have e₂ := block_exact ha hg hv ((layer_spec b hv).mp h₂)
  have hc₁ : (block (maskSets p w) U).card = 3 := by rw [e₁,members_card hl,hl']
  have hc₂ : (block (maskSets p w) V).card = 3 := by rw [e₂,members_card hg,hg']
  have hd := h.apart _ _ hu hv (fun e => hne (congrArg Nine.code e)) hc₁ hc₂ (by simp) (by simp)
  rw [e₁,e₂] at hd
  exact found_shared hl hg hf hd

theorem conflict_excludes (b : BitRow bs w t) (ha : Frame (maskSets p w))
    (h : Basic40 (maskSets p w) ∅) (u l v g : ℕ) : ¬ hit t (conflict p bs u l v g) := by
  intro he
  unfold conflict at he
  split at he
  · rename_i hp
    obtain ⟨eu,el,hu,hl⟩ := shapes hp
    split at he
    · rename_i he'
      rw [beq_iff_eq,keys_length] at he'
      have ht := block_exact ha hl hu ((layer_spec b hu).mp (by rw [eu,el]; exact he))
      have hk : (block (maskSets p w) (decode u)).card = 4 := by rw [ht,members_card hl,he']
      have hh := h.tetra (decode u) hu hk (by simp) (.inr (by simp))
      simp at hh
    split at he
    · rename_i ht
      simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,keys_length] at ht
      obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := ht
      obtain ⟨ev,eg,hv,hg⟩ := shapes h₁
      rw [hit_both] at he
      exact meeting b ha h hu hl hv hg (by rwa [eu,ev]) h₃ h₄ (by rwa [eu,el,ev,eg])
        (by rw [eu,el]; exact he.1) (by rw [ev,eg]; exact he.2)
    exact unhit_zero he
  exact unhit_zero he

end RankCompetition.NR01.Odd.Ten.Verify
