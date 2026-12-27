module

public import RankCompetition.NR01.CapTogether

/-!
A ruled-out local configuration must have a hidden point sharing at least four of its six labels. This weakening is useful for checking many cuts at once.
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

theorem danger (b : BitRow bs w t) (ha : Frame (maskSets p w)) (h : Rules39 (maskSets p w) H)
    (hu : U.card = 6) (hl : L ⊆ U) (hs : L.card = 3 ∨ L.card = 4)
    (hd : hit t (denied p bs (code U) (code L))) :
    ∃ X ∈ H, 4 ≤ (X ∩ U).card := by
  have hc : hit t (layer p bs (code U) (code L)) := by
    unfold denied at hd
    split at hd
    · exact hd
    by_contra hz
    have hn := Bool.eq_false_iff.mpr hz
    simp [hit,minus,Nat.testBit_xor,Nat.testBit_and,hn] at hd
  have he := block_exact ha hl hu ((layer_spec b hu).mp hc)
  have hm : (block (maskSets p w) U).card = L.card := by rw [he,members_card hl]
  by_contra! hx
  have h1 : Disjoint H (near (maskSets p w) U) := by
    apply disjoint_left.mpr
    intro Z hz hn
    obtain ⟨R,hr,hrz⟩ := (mem_filter.mp hn).2
    have heq : 4 = (R ∩ Z).card := Eq.symm hrz
    exact (hx Z hz).not_ge (le_trans (le_of_eq heq) (card_le_card
      (fun i hi => mem_inter.mpr ⟨(mem_inter.mp hi).2,(mem_filter.mp hr).2 (mem_inter.mp hi).1⟩)))
  have h2 : Disjoint H (block (maskSets p w) U) := by
    apply disjoint_left.mpr
    intro X hX hy
    have hv := hx X hX
    rw [inter_eq_left.mpr (mem_filter.mp hy).2,ha.complete X (mem_filter.mp hy).1] at hv
    omega
  rcases hs with hs|hs
  · have hc' := h.complete U hu (hm.trans hs) h1
    have hq : hit t (twice (keys (code (transverse (maskSets p w) U)))
        (together p bs (code U) (code L))) := by
      apply hit_twice
      refine hc'.trans (card_le_card fun i hi => ?_)
      obtain ⟨hi,hf⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi,same_bit b ha hl he (card_pos.mp (by omega)) hi hf⟩
    rw [common he,code_remove] at hq
    simp only [denied,keys_length,decode_code,hs,show (3 == 4) = false from rfl,
      Bool.false_eq_true,ite_false] at hd
    exact (hit_minus hc).mp hd hq
  have ht := h.tetra U hu (hm.trans hs) h2 (.inr h1)
  rw [disjoint_iff_inter_eq_empty.mp h1,card_empty] at ht
  omega

end RankCompetition.NR01.Odd.Ten.Verify
