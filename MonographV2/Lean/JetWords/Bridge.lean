import JetWords.Shape
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

namespace JetWords
variable {m : Layout} {ι : Type*} [Fintype ι]

def mass (x : ι → ℤ) : ℤ := ∑ i, |x i|

theorem mass_nonneg (x : ι → ℤ) : 0 ≤ mass x :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem mass_entry (x : ι → ℤ) (i : ι) : |x i| ≤ mass x :=
  Finset.single_le_sum (f:=fun j => |x j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

/-- The real-valued interpretation of these coefficients uses the common
denominator 2^128. Each product gets one additional signed tail. -/
structure Jet (m : Layout) where
  c : ℤ
  a : X m → ℤ
  q : Y m → ℤ

def Jet.encode (x : Jet m) : Packed :=
  ⟨x.c, word places Fin.val x.a, word places (wideIndex m) x.a,
    word places (slot m) x.q, mass x.a, mass x.q⟩

def Jet.Good (x : Jet m) : Prop := |x.c| + mass x.a + mass x.q ≤ limit

theorem encode_bounded (x : Jet m) : x.encode.bounded = true ↔ x.Good :=
  decide_eq_true_iff

theorem Jet.bounds {x : Jet m} (hx : x.Good) :
    |x.c| ≤ limit ∧ mass x.a ≤ limit ∧ mass x.q ≤ limit := by
  have := mass_nonneg x.a
  have := mass_nonneg x.q
  have := abs_nonneg x.c
  unfold Good at hx
  omega

theorem short_card (h : m.valid = true) : Fintype.card (X m) ≤ 32768 := by
  rw [Layout.valid,decide_eq_true_eq] at h
  rw [Fintype.card_fin]
  have hs := Nat.mul_le_mul_left m.n h.1
  rw [Nat.mul_one] at hs
  unfold Layout.size at h
  omega

theorem long_card (h : m.valid = true) : Fintype.card (Y m) ≤ 32768 := by
  rw [Layout.valid, decide_eq_true_eq] at h
  exact (cardY m).trans_le h.2

def room : ℤ := 2^bias

theorem total_exact {e : ι → ℕ} (he : Function.Injective e) (hc : Fintype.card ι ≤ 32768)
    (x : ι → ℤ) (hx : ∀ i, |x i| < room) :
    total (stripe places e) (word places e x) = mass x := by
  apply normWord_exact he (by decide : bias + 2 ≤ places)
  · intro i
    exact ⟨(abs_lt.mp (hx i)).1.le,(abs_lt.mp (hx i)).2⟩
  · calc
      (∑ i, |x i|) ≤ ∑ _ : ι, room := Finset.sum_le_sum (fun i _ => (hx i).le)
      _ = Fintype.card ι * room := by simp
      _ ≤ 32768 * room := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by decide)
      _ < 2^places - 1 := by decide +kernel

theorem cut_exact {e : ι → ℕ} (he : Function.Injective e)
    {s : ℕ} (hs : s ≤ bias) (x : ι → ℤ) (hx : ∀ i, |x i| < room) :
    cut s (stripe places e) (word places e x) =
    word places e (fun i => x i / 2^s) := by
  apply divideWord_exact he
  · rw [Nat.add_sub_of_le hs]
    decide
  · intro i
    rw [←pow_add, Nat.add_sub_of_le hs]
    exact ⟨(abs_lt.mp (hx i)).1.le,(abs_lt.mp (hx i)).2⟩

theorem make_eq (hv : m.valid = true) (x : Jet m)
    (ha : ∀ i, |x.a i| < room) (hq : ∀ i, |x.q i| < room) :
    make m x.c (word places Fin.val x.a) (word places (wideIndex m) x.a)
      (word places (slot m) x.q) = x.encode := by
  rw [make,short_eq,long_eq,total_exact Fin.val_injective (short_card hv) x.a ha,
    total_exact (inject_slot m) (long_card hv) x.q hq]
  rfl

end JetWords
