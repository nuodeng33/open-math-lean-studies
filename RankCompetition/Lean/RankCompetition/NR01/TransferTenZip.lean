module

public import RankCompetition.NR01.TransferTenMerge

/-! A successful packed comparison carries every selected
source word into one of the destination fields. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

variable {x y : Layer} {v w s t i j u n : ℕ} {p q : Filtered}

lemma slide_sparse (h : Sparse p.live) (n j : ℕ) :
    Sparse (slide n p j).live := by
  induction j with
  | zero => exact h
  | succ j ih =>
    let a := slide n p j
    let z := bank n ^^^ a.live
    exact move_live ih ((((z <<< (32*n))-z) / (2^32-1)) >>> j) (2^j)

lemma slide_carries (h : Sparse p.live) (h' : (slide n p j).valid) :
    Carries (slide n p j) w ↔ Carries p w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let a := slide n p j
    have hv : (slide n p j).valid = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h').1).1
    let z := bank n ^^^ a.live
    exact (move_carries (slide_sparse h n j)
      ((((z <<< (32*n))-z) / (2^32-1)) >>> j) (2^j) h').trans (ih hv)

def onBit (s i : ℕ) := s.testBit (32*i) = true

lemma sparse_iff (h : Sparse s) : onBit s i ↔ get 32 s i = 1 := by
  change s.testBit (32*i+0) = true ↔ _
  rw [← get_bit (by decide : 0 < 32)]
  have hv := h i
  generalize get 32 s i = t at *
  interval_cases t <;> decide

lemma bank_iff : onBit (bank n) i ↔ i < n := by
  rw [sparse_iff (sparse_bank _)]
  rcases lt_or_ge i n with h|h
  · rw [in_bank h]; exact iff_of_true rfl h
  rw [out_bank h]
  exact iff_of_false (by decide) h.not_gt

lemma start_iff : Carries (start x v) w ↔
    ∃ i < x.size, onBit v i ∧ get 32 x.word i = w := by
  have h := (sparse_bank x.size).and_left v
  have he (i : ℕ) : get 32 (bank x.size &&& v) i = 1 ↔ i < x.size ∧ onBit v i := by
    rw [← sparse_iff h]
    change ((bank x.size) &&& v).testBit (32*i) = true ↔ _
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact and_congr bank_iff Iff.rfl
  unfold Carries start
  simp only [full]
  refine exists_congr fun i => ?_
  rw [Nat.and_comm (spread _),h.mask_get]
  have hh := he i
  split <;> tauto

def Has (x : Layer) (w : ℕ) := ∃ i < x.size, get 32 x.word i = w

lemma compress_iff (h : (compress x v).valid) :
    Carries (compress x v) w ↔ ∃ i < x.size, onBit v i ∧ get 32 x.word i = w :=
  (slide_carries (p := start x v) ((sparse_bank x.size).and_left v) h).trans start_iff

lemma compress_exit (h : (compress x v).valid) (hc : Carries (compress x v) w) :
    Has x w := by
  obtain ⟨i,hi,_,he⟩ := (compress_iff h).mp hc
  exact ⟨i,hi,he⟩

lemma equal_eq (h : equal p q) : p.valid ∧ p = q := by
  cases p
  cases q
  simp only [equal,Bool.and_eq_true,beq_iff_eq,Filtered.mk.injEq] at *
  exact ⟨h.1.1.1,h.1.1.1.trans h.1.1.2.symm,h.1.2,h.2⟩

lemma shifted_field {z : ℕ} (h : Sparse z) (hi : i < 32) :
    get 32 (z <<< i) j = get 32 z j * 2^i := by
  rw [Nat.shiftLeft_eq]
  induction j generalizing z with
  | zero =>
    have hl := h 0
    rw [get_zero] at hl
    have hp : 2^i < (2:ℕ)^32 := Nat.pow_lt_pow_right (by decide) hi
    rw [get_zero,get_zero,Nat.mul_mod,Nat.mod_eq_of_lt hp]
    apply Nat.mod_eq_of_lt
    exact (Nat.mul_le_mul_right _ hl).trans_lt (by rwa [one_mul])
  | succ j ih =>
    have hl := h 0
    rw [get_zero] at hl
    have hp : z % 2^32 * 2^i < (2:ℕ)^32 :=
      (Nat.mul_le_mul_right _ hl).trans_lt (by rw [one_mul]; exact Nat.pow_lt_pow_right (by decide) hi)
    have hh := congrArg (fun t : ℕ => t * 2^i) (Nat.mod_add_div z (2^32))
    rw [add_mul,mul_assoc] at hh
    rw [get_succ,← hh,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt hp,zero_add,get_succ]
    exact ih fun k => by rw [← get_succ]; exact h _

theorem link_next (h : link x y s t i) (hi : i < 30) (hj : j < x.size) (hs : onBit s j) :
    Has y (get 32 x.word j ||| 2^i) := by
  obtain ⟨hv,he⟩ := equal_eq h
  have hq : (compress y t).valid = true := he ▸ hv
  obtain ⟨k,hk,hw⟩ := (compress_iff (v := s) (x := x) hv).mpr ⟨j,hj,hs,rfl⟩
  have hl : Sparse (compress x s).live :=
    slide_sparse (p := start x s) ((sparse_bank x.size).and_left _) _ _
  apply compress_exit hq
  rw [← he]
  refine ⟨k,hk,?_⟩
  change get 32 ((compress x s).data ||| ((compress x s).live <<< i)) k = _
  rw [get_or,shifted_field hl (by omega),hk,one_mul,hw]
end RankCompetition.NR01.Odd.Ten.Fast
