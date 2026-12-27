module

public import RankCompetition.NR01.TransferTenDigits

/-! One step of the compaction network preserves the words
at occupied positions. Only the disjointness and the
absence of dropped fields need verification. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.NR01.Gale.Bits
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Fast

variable {a b c u v j w d i : ℕ} {p : Filtered}

def Carries (p : Filtered) (w : ℕ) :=
  ∃ i, get 32 p.live i = 1 ∧ get 32 p.data i = w

def moveOnly (m : ℕ) (p : Filtered) (d : ℕ) : Filtered :=
  let stay := p.live ^^^ m
  let placed := m >>> (32*d)
  ⟨p.valid && (placed <<< (32*d) == m) && (stay &&& placed == 0),
    stay ||| placed,(p.data &&& spread stay) ||| ((p.data &&& spread m) >>> (32*d))⟩

lemma down_ok (h : (a >>> (32*d) <<< (32*d)) = a)
    (ha : get 32 a i = 1) : d ≤ i := by
  by_contra! hn
  have hl : a.testBit (32*i+0) = true := by
    rw [← get_bit (by decide : 0 < 32),ha]
    decide
  rw [← h,Nat.testBit_shiftLeft,decide_eq_false (by omega),Bool.false_and] at hl
  contradiction

lemma xor_split (h : Sparse p.live) (v i : ℕ) :
    get 32 p.live i = 1 ↔
      get 32 (p.live ^^^ (v &&& p.live)) i = 1 ∨ get 32 (v &&& p.live) i = 1 := by
  rw [get_xor]
  have ha := h i
  have hb := get_and 32 v p.live i
  have hl : get 32 (v &&& p.live) i ≤ get 32 p.live i := by rw [hb];exact Nat.and_le_right
  generalize get 32 p.live i = a at *
  generalize get 32 (v &&& p.live) i = b at *
  have hc : b ≤ 1 := by omega
  interval_cases a <;> interval_cases b <;> decide

lemma move_live (h : Sparse p.live) (v d : ℕ) :
    Sparse (moveOnly (v &&& p.live) p d).live :=
  (h.xor (h.and_right v)).or ((h.and_right v).down d)

lemma move_carries (h : Sparse p.live) (v d : ℕ)
    (hok : (moveOnly (v &&& p.live) p d).valid) :
    Carries (moveOnly (v &&& p.live) p d) w ↔ Carries p w := by
  let m := v &&& p.live
  let s := p.live ^^^ m
  have hm : Sparse m := h.and_right v
  have hs : Sparse s := h.xor hm
  change (p.valid && ((m >>> (32*d)) <<< (32*d) == m) &&
    (s &&& (m >>> (32*d)) == 0)) = true at hok
  simp only [Bool.and_eq_true,beq_iff_eq] at hok
  have hsep (i : ℕ) : get 32 s i &&& get 32 m (i+d) = 0 := by
    rw [← get_right,← get_and,hok.2]
    exact get_eq_zero (t := 0) (by decide) (Nat.zero_le _)
  have hv (i : ℕ) :
      get 32 (moveOnly m p d).live i = 1 ∧ get 32 (moveOnly m p d).data i = w ↔
        (get 32 s i = 1 ∧ get 32 p.data i = w) ∨
        (get 32 m (i+d) = 1 ∧ get 32 p.data (i+d) = w) := by
    change get 32 (s ||| (m >>> (32*d))) i = 1 ∧
      get 32 ((p.data &&& spread s) ||| ((p.data &&& spread m) >>> (32*d))) i = w ↔ _
    rw [get_or,get_or,get_right,get_right,hs.mask_get,hm.mask_get]
    have h₁ := hs i
    have h₂ := hm (i+d)
    have hx := hsep i
    generalize get 32 s i = a at *
    generalize get 32 m (i+d) = b at *
    interval_cases a <;> interval_cases b <;> simp at hx ⊢
  constructor
  · rintro ⟨i,hi,hx⟩
    rcases (hv i).mp ⟨hi,hx⟩ with ⟨he,hw⟩|⟨he,hw⟩
    · exact ⟨i,(xor_split h v i).mpr (Or.inl he),hw⟩
    exact ⟨i+d,(xor_split h v _).mpr (Or.inr he),hw⟩
  rintro ⟨i,hi,hx⟩
  rcases (xor_split h v _).mp hi with he|he
  · exact ⟨i,(hv i).mpr (Or.inl ⟨he,hx⟩)⟩
  have hl := down_ok hok.1.2 he
  refine ⟨i-d,(hv _).mpr (Or.inr ?_)⟩
  rw [Nat.sub_add_cancel hl]
  exact ⟨he,hx⟩
end RankCompetition.NR01.Odd.Ten.Fast
