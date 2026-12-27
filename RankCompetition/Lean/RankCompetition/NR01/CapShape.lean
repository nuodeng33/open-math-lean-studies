module

public import RankCompetition.NR01.CapDanger

/-!
Two elementary mask fields specify a six-set and the sites omitted by its centers. All shape conditions are included in the verifier.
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

theorem shapes {u l : ℕ} (h : proper u l) :
    code (decode u) = u ∧ code (decode l) = l ∧ (decode u).card = 6 ∧
    decode l ⊆ decode u := by
  simp only [proper,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,keys_length] at h
  obtain ⟨⟨⟨hu,hl⟩,hs⟩,he⟩ := h
  refine ⟨name_of_lt hu,name_of_lt hl,hs,code_subset.mp ?_⟩
  rw [name_of_lt hl,name_of_lt hu,Nat.and_comm,he]

theorem unhit_zero : ¬ hit t 0 := by simp [hit]

theorem hit_both {a b : ℕ} : hit t (a &&& b) ↔ hit t a ∧ hit t b := by
  simp [hit,Nat.testBit_and]

theorem incident (b : BitRow bs w t) (ha : Frame (maskSets p w))
    (h : Rules39 (maskSets p w) {X}) {u l : ℕ}
    (hh : hit t (claims p bs u l)) :
    4 ≤ (X ∩ decode u).card ∧ code (decode u) = u := by
  unfold claims at hh
  split at hh
  · rename_i hv
    rw [Bool.and_eq_true] at hv
    obtain ⟨hg,hl⟩ := hv
    obtain ⟨he,hf,hu,hs⟩ := shapes hg
    simp only [Bool.or_eq_true,beq_iff_eq,keys_length] at hl
    have ht : hit t (denied p bs (code (decode u)) (code (decode l))) := by
      rw [he,hf]; exact hh
    obtain ⟨Z,hZ,hz⟩ := danger b ha h hu hs hl ht
    rw [mem_singleton] at hZ
    exact ⟨hZ ▸ hz,he⟩
  exact (unhit_zero hh).elim

end RankCompetition.NR01.Odd.Ten.Verify
