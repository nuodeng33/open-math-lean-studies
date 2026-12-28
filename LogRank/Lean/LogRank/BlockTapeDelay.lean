module

public import LogRank.GridAverage

/-! The number of initial chunks missing a given subset.
A chunk contains 512 independent draws with replacement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset Signal Grid
open scoped Classical
variable {n k : ℕ}

abbrev TapeChunk (n : ℕ) := Fin 512 → Fin n
abbrev TapeLine (n k : ℕ) := Fin k → TapeChunk n

def tapeDry (S : Finset (Fin n)) (z : TapeChunk n) := ∀ i, z i ∈ Sᶜ

/-- If there is no hit, the delay is the full length of the line. -/
def tapeDelay (S : Finset (Fin n)) : {k : ℕ} → TapeLine n k → ℕ
  | 0, _ => 0
  | k+1, w => if tapeDry S (w 0) then tapeDelay S (fun j : Fin k => w j.succ) + 1 else 0

theorem tapeDelay_cons (S : Finset (Fin n)) (z : TapeChunk n) (w : TapeLine n k) :
    tapeDelay S (Fin.cons z w) = if tapeDry S z then tapeDelay S w + 1 else 0 := by
  simp only [tapeDelay, Fin.cons_zero, Fin.cons_succ]

theorem tapeDelay_hit (S : Finset (Fin n)) (w : TapeLine n k) (h : tapeDelay S w < k) :
    ∃ i : Fin k, i.val = tapeDelay S w ∧ ∃ b, w i b ∈ S := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hd : tapeDry S (w 0)
    · let v : TapeLine n k := fun j => w j.succ
      have he : tapeDelay S w = tapeDelay S v + 1 := by rw [tapeDelay, ite_eq_left hd]
      obtain ⟨i,hi,b,hb⟩ := ih v (by omega)
      exact ⟨i.succ, by rw [Fin.val_succ, hi, he], b, hb⟩
    · refine ⟨0, by rw [tapeDelay, ite_eq_right hd]; rfl, ?_⟩
      by_contra! hx
      exact hd fun b => mem_compl.mpr (hx b)

private theorem tape_power {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ 63/64) :
    x^512 ≤ 1/16 := by
  have hp : 2 ≤ (1+(1:ℝ)/63)^128 := by
    apply le_trans _ (one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/63) 128)
    norm_num
  have hh : x^128 ≤ 1/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    apply (mul_le_mul_of_nonneg_left hp (pow_nonneg hx 128)).trans
    rw [← mul_pow]
    apply pow_le_one₀ (by positivity)
    linarith only [hb]
  rw [show 512 = 128*4 by decide, pow_mul]
  exact (pow_le_pow_left₀ (pow_nonneg hx _) hh 4).trans (by norm_num)

private theorem dry_avg (S : Finset (Fin n)) (f : (Fin k → Fin n) → Prop)
    (hf : ∀ z, f z ↔ ∀ i, z i ∈ Sᶜ) :
    avg (fun z => if f z then (1:ℝ) else 0) = frac Sᶜ ^ k := by
  rw [← avg_list]
  congr 1
  funext z
  by_cases hz : f z
  · rw [ite_eq_left hz, ite_eq_left ((hf z).mp hz)]
  rw [ite_eq_right hz, ite_eq_right (mt (hf z).mpr hz)]

theorem tape_miss (hn : 0 < n) (S : Finset (Fin n)) (hs : n ≤ 64*S.card) :
    avg (fun z : TapeChunk n => if tapeDry S z then (1:ℝ) else 0) ≤ 1/16 := by
  apply (dry_avg S (tapeDry S) (fun _ => Iff.rfl)).le.trans
  apply tape_power (frac_range _).1
  rw [frac, Fintype.card_fin, div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 64)]
  have he := card_compl_add_card S
  rw [Fintype.card_fin] at he
  exact_mod_cast (show Sᶜ.card*64 ≤ 63*n by omega)

end LogRank.BlockLift
