import KSFinalRjFamily

namespace KSFinal
noncomputable section
namespace RamifiedJet
open PowerSeries

variable {K V : Type*} [Field K] {E H e q D : ℕ}

def TopHalf (E e : ℕ) : Prop := e ≤ E ∧ E < e + e

def Cutoff (M : Menu) (n : ℕ) : Prop := ∀ e q, (e,q) ∈ M → q ≤ n

theorem top_multiple {a E : ℕ} (ha : 0 < a) (haE : a ≤ E) :
    ∃ e, TopHalf E e ∧ a ∣ e := by
  refine ⟨a * (E / a),?_,dvd_mul_right _ _⟩
  have hm := Nat.mod_lt E ha
  have hd := Nat.mod_add_div E a
  have h := Nat.mul_le_mul_left a (Nat.div_pos haE ha)
  rw [Nat.mul_one] at h
  exact ⟨by omega,by omega⟩

theorem top_forced {M : Menu} (hp : Positive M) (hh : Hits M E) (hs : Safe M H)
    (hc : Cutoff M (E*H)) (hH : 0 < H) (he : TopHalf E e) :
    ∃ q, (e,q) ∈ M ∧ e*H ≤ q := by
  obtain ⟨a,q,hm,hd⟩ := hh e (by unfold TopHalf at he; omega) he.1
  have hu := Nat.le_of_mul_le_mul_right ((hs a q hm).trans (hc a q hm)) hH
  have hl := Nat.le_of_dvd (hp _ _ hm) hd
  obtain ⟨b,hb⟩ := hd
  have eq : a = e := by
    by_cases h : b < 2
    · have hb' : b = 0 ∨ b = 1 := by omega
      rcases hb' with h | h
      · rw [h,mul_zero] at hb
        have := hp _ _ hm
        omega
      · rw [h,mul_one] at hb
        exact hb
    · have ht := Nat.mul_le_mul_left e (le_of_not_gt h)
      rw [← hb,Nat.mul_two] at ht
      exact False.elim (he.2.not_ge (ht.trans hu))
  rw [eq] at hm
  exact ⟨q,hm,hs _ _ hm⟩

def standard (E H : ℕ) : Menu := {p | TopHalf E p.1 ∧ p.2 = p.1 * H}

theorem standard_hits (E H : ℕ) : Hits (standard E H) E := by
  intro a ha haE
  obtain ⟨e,he,hd⟩ := top_multiple ha haE
  exact ⟨e,e*H,⟨he,rfl⟩,hd⟩

theorem standard_safe (E H : ℕ) : Safe (standard E H) H := by
  intro e q h
  exact h.2.ge

theorem standard_pos (E H : ℕ) : Positive (standard E H) := by
  intro e q h
  have : E < e+e := h.1.2
  omega

theorem standard_cap (E H : ℕ) : Cutoff (standard E H) (E*H) := by
  intro e q h
  have hq : q = e*H := h.2
  exact hq.trans_le (Nat.mul_le_mul_right H h.1.1)

end RamifiedJet
end
end KSFinal
