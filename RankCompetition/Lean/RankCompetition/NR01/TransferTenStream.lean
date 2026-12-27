module

public import RankCompetition.NR01.TransferTenThreshold
public import RankCompetition.NR01.TransferTenFastAudit

/-! Compacting the candidate stream cannot manufacture a new
mask. Every successful terminal field must occur in the
original list at some position. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

variable {a b : ℕ} {x y : Layer} {s : List (ℕ × ℕ)}

lemma chunk_has {c : ℕ × ℕ} (h : Has (chunk c x) a) :
    a ∈ unpackBlock c ∨ Has x a := by
  obtain ⟨i,hi,he⟩ := h
  change i < c.1 + x.size at hi
  rw [← he]
  change _ ∨ Has x (get 32 (c.2 % 2^(32*c.1) + (x.word <<< (32*c.1))) i)
  by_cases hc : i < c.1
  · refine Or.inl (List.mem_map.mpr ⟨i,List.mem_range.mpr hc,?_⟩)
    change get 32 c.2 i = get 32 (c.2 % 2^(32*c.1) + (x.word <<< (32*c.1))) i
    apply bits_eq (get_lt _ _ _) (get_lt _ _ _)
    intro j hj
    rw [get_bit hj,get_bit hj,Nat.shiftLeft_eq,mul_comm x.word,add_comm (c.2 % 2^(32*c.1)),
      Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity))]
    simp [show 32*i+j < 32*c.1 by omega]
  right
  refine ⟨i-c.1,by omega,?_⟩
  rw [show i = (i-c.1)+c.1 by omega]
  simp only [Nat.add_sub_cancel]
  rw [← get_right 32 _ (i-c.1) c.1,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,mul_comm x.word,
    Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),zero_add]

lemma flatten_has (h : Has (s.foldr chunk ⟨0,0⟩) a) : a ∈ s.flatMap unpackBlock := by
  induction s with
  | nil =>
    obtain ⟨i,hi,_⟩ := h
    exact False.elim ((Nat.not_lt_zero i) hi)
  | cons c s ih =>
    rw [List.flatMap_cons,List.mem_append]
    exact (chunk_has h).imp_right ih

theorem send_mem {p F v k i : ℕ} (h : send x (stream p F) v k) (hi : i < x.size)
    (hv : onBit v i) : get 32 x.word i ∈ candidates p F := by
  obtain ⟨hh,he⟩ := equal_eq h
  have hs := (compress_iff hh).mpr ⟨i,hi,hv,rfl⟩
  rw [he] at hs hh
  exact flatten_has (compress_exit hh hs)
end RankCompetition.NR01.Odd.Ten.Fast
