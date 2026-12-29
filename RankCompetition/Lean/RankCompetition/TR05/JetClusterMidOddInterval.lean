module

public import RankCompetition.TR05.JetClusterMidOddSpread

/-!
Each low row receives at most one whole packet. Each high row receives
at most one piece, strictly before the first high-to-high destination.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidOdd

variable {A q s : ℕ}

variable {k : ℕ} {p : Packet} {i j t : Fin A}

theorem location (h : 0 < (spread A s k p i j).mass) :
    A-s ≤ i.val ∧ i.val < s ∧
      ((i.val < 2*(A-s) ∧ j.val = i.val-(A-s) ∧ spread A s k p i j = p) ∨
       (2*(A-s) ≤ i.val ∧ start A s k i.val ≤ j.val ∧ j.val < start A s k i.val+k ∧
         spread A s k p i j = part p k (j.val-start A s k i.val))) := by
  unfold spread at *
  split at h
  · rename_i hi
    refine ⟨hi.1,hi.2,?_⟩
    rw [ite_eq_left hi]
    split at h
    · rename_i he
      unfold one at h
      split at h
      · rename_i hj
        exact .inl ⟨he,hj,by simp [he,one,hj]⟩
      · exact False.elim (Nat.lt_irrefl 0 h)
    · rename_i he
      unfold band at h
      split at h
      · rename_i hj
        exact .inr ⟨not_lt.mp he,hj.1,hj.2,by simp [he,band,hj]⟩
      · exact False.elim (Nat.lt_irrefl 0 h)
  · exact False.elim (Nat.lt_irrefl 0 h)

theorem start_gap (s k : ℕ) (hi : 2*(A-s) ≤ i.val) (ht : i.val < t.val) :
    start A s k i.val+k ≤ start A s k t.val := by
  have h := Nat.mul_le_mul_left k (show i.val-2*(A-s)+1 ≤ t.val-2*(A-s) by omega)
  rw [Nat.mul_succ] at h
  unfold start
  omega

theorem unique (h : 0 < (spread A s k p i j).mass)
    (h' : 0 < (spread A s k p t j).mass) : i = t := by
  obtain ⟨hi,_,e₁⟩ := location h
  obtain ⟨ht,_,e₂⟩ := location h'
  have hs (m : ℕ) : A-s ≤ start A s k m := Nat.le_add_right ..
  have := hs i.val
  have := hs t.val
  rcases e₁ with ⟨_,_,_⟩ | ⟨hu,_,_,_⟩ <;> rcases e₂ with ⟨_,_,_⟩ | ⟨hv,_,_,_⟩
  · exact Fin.ext (by omega)
  · omega
  · omega
  · rcases lt_trichotomy i.val t.val with hl | hl | hl
    · have := start_gap s k hu hl
      omega
    · exact Fin.ext hl
    · have := start_gap s k hv hl
      omega

theorem spread_earlier (H : Bounds A q s) (E : Enough A q s p k)
    (h : 0 < (spread A s k p i j).mass) :
    j ≠ i ∧ j ≠ H.rotate i ∧ j.val < 2*(A-s) := by
  obtain ⟨hi,ht,he⟩ := location h
  have := H.short
  have hx : j.val < i.val ∧ j.val < 2*(A-s) := by
    rcases he with ⟨_,_,_⟩ | ⟨hu,_,_,_⟩
    · omega
    · have := ends E i ht hu
      omega
  have hy : i.val < (H.rotate i).val := by rw [H.step,ite_eq_left ht]; omega
  exact ⟨fun h => hx.1.ne (congrArg Fin.val h),
    fun h => (hx.1.trans hy).ne (congrArg Fin.val h),hx.2⟩

end RankCompetition.TR05.Jet.Cluster.MidOdd
