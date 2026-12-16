import ParityPatch

/-! Exact mask arithmetic for (5). Each omitted tie has negative sign
    through index 36, and positive sign from 37 on. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Plane Finset Length827Bridge

def priceSkip (m : Choice) := skipped .price m 68
def coinSkip (m : Choice) := skipped .coin m 68
def emptyMask : Choice := fun _ _ => false
def endMask : Choice := fun c _ => decide (12*36 < c)

def signLe (m n : Choice) :=
  ∀ i, 1 ≤ i → i ≤ 68 →
    (if i ≤ 36 then (onTie m i = true → onTie n i = true)
     else (onTie n i = true → onTie m i = true))

def suffixOK (m : Choice) :=
  ∀ i j, 1 ≤ i → i ≤ 36 → 36 < j → j ≤ 68 → onTie m i = true → onTie m j = true

def nested (m n : Choice) :=
  ∀ i, 1 ≤ i → i ≤ 68 → onTie n i = true → onTie m i = true

theorem skip_monotone {m n : Choice} (h : signLe m n) :
    priceSkip m ≤ priceSkip n ∧ coinSkip m ≤ coinSkip n := by
  have hu (i : ℕ) (hi : i ∈ range 68) :
      charge m .price i ≤ charge n .price i ∧ charge m .coin i ≤ charge n .coin i := by
    have h' := h (i+1) (by omega) (mem_range.mp hi)
    unfold onTie at h'
    simp only [charge,Length827Grid.term]
    rcases le_or_gt (i+1) 36 with he|he
    · rw [if_pos he] at h'
      rw [if_pos (show 12*(i+1) < 255+5*(i+1) by omega)]
      split_ifs <;> simp_all <;> omega
    · rw [if_neg he.not_ge] at h'
      rw [if_neg (show ¬12*(i+1) < 255+5*(i+1) by omega)]
      split_ifs <;> simp_all <;> omega
  simp only [priceSkip,coinSkip,skip_sum]
  exact ⟨sum_le_sum fun i hi => (hu i hi).1,sum_le_sum fun i hi => (hu i hi).2⟩

theorem corners :
    priceSkip endMask = -12510 ∧ coinSkip endMask = -7992 ∧
    priceSkip (headMask 36) = 16560 ∧ coinSkip (headMask 36) = 20160 ∧
    priceSkip emptyMask = 4050 ∧ coinSkip emptyMask = 12168 ∧
    priceSkip full = 0 ∧ coinSkip full = 0 := by
  decide +kernel

theorem skip_box (m : Choice) :
    -12510 ≤ priceSkip m ∧ priceSkip m ≤ 16560 ∧
    -7992 ≤ coinSkip m ∧ coinSkip m ≤ 20160 := by
  have h1 : signLe endMask m := by
    intro i hi he
    simp only [onTie,endMask,decide_eq_true_eq];split <;> intros <;> omega
  have h2 : signLe m (headMask 36) := by
    intro i hi he
    simp only [head_iff];split <;> intros <;> omega
  obtain ⟨a,b,c,d,_⟩ := corners
  obtain ⟨h1',h2'⟩ := skip_monotone h1
  obtain ⟨h3',h4'⟩ := skip_monotone h2
  exact ⟨a ▸ h1', c ▸ h3', b ▸ h2', d ▸ h4'⟩

theorem skip_suffix {m : Choice} (h : suffixOK m) :
    priceSkip m ≤ priceSkip emptyMask ∧ coinSkip m ≤ coinSkip emptyMask := by
  by_cases hi : ∃ i : ℕ, 1 ≤ i ∧ i ≤ 36 ∧ onTie m i = true
  · obtain ⟨i,hi,hj,hk⟩ := hi
    have hu : signLe m full := by
      intro j hl ht
      split
      · exact fun _ => rfl
      · exact fun _ => h i j hi hj (by omega) ht hk
    obtain ⟨_,_,_,_,a,b,c,d⟩ := corners
    obtain ⟨h1,h2⟩ := skip_monotone hu
    rw [a,b]
    rw [c] at h1; rw [d] at h2
    exact ⟨h1.trans (by decide),h2.trans (by decide)⟩
  apply skip_monotone
  intro i hl ht
  split
  · exact fun h' => (hi ⟨i,hl,by assumption,h'⟩).elim
  · exact fun h' => (Bool.false_ne_true h').elim

theorem skip_difference {m n : Choice} (h : nested m n) :
    -7992 ≤ coinSkip n - coinSkip m ∧ coinSkip n - coinSkip m ≤ 20160 := by
  let v : Choice := fun c p => !m c p || n c p
  have e : coinSkip n - coinSkip m = coinSkip v := by
    simp only [coinSkip,skip_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    have h' := h (i+1) (by omega) (mem_range.mp hi)
    unfold onTie at h'
    simp only [charge,v]
    have hx (a b : Bool) (z : ℤ) (hh : b = true → a = true) :
        (if b then 0 else z) - (if a then 0 else z) =
          (if (!a || b) then 0 else z) := by cases a <;> cases b <;> simp_all
    exact hx _ _ _ h'
  rw [e]
  exact (skip_box v).2.2

end MAIS.CoinLine.Parity.Original
