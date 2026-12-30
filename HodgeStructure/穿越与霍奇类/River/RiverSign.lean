import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace FieldShape

def test (p slope A B : ℤ) : Prop := ∃ m : ℤ, A=p^2*m ∧ p^2 ∣ B-slope*p*m

def patch (p u v i j : ℤ) : Prop :=
  test p (-4) ((p^2-1)*u+v) ((p^2-1)*u*i+v*j)

theorem positive (p : ℤ) : test p 4 (p^2-1+1) (4*p) :=
  ⟨1,by ring,by simp⟩

theorem no_eight {p : ℤ} (hp : 3 ≤ p) (ho : Odd p) (hd : p ∣ 8) : False := by
  have hle := Int.le_of_dvd (by omega : (0:ℤ)<8) hd
  obtain ⟨x,hx⟩ := ho
  have hh : p=3 ∨ p=5 ∨ p=7 := by omega
  rcases hh with rfl|rfl|rfl <;> omega

theorem no_same {p : ℤ} (hp : 3 ≤ p) (ho : Odd p) (i k : ℤ) :
    ¬ patch p 1 1 i (i+4*p+p^2*k) := by
  rintro ⟨m,hm,h⟩
  have hp0 : p ≠ 0 := by omega
  have hp2 : p^2 ≠ 0 := pow_ne_zero 2 hp0
  have hm' : m=1 := mul_left_cancel₀ hp2 (by rw [←hm];ring)
  subst m
  obtain ⟨t,ht⟩ := h
  apply no_eight hp ho
  refine ⟨t-i-k,mul_left_cancel₀ hp0 ?_⟩
  linear_combination ht

theorem no_opposite {p : ℤ} (hp : 3 ≤ p) (i j : ℤ) : ¬ patch p 1 (-1) i j := by
  rintro ⟨m,hm,_⟩
  have hd : p^2 ∣ 2 := by
    refine ⟨1-m,?_⟩
    linear_combination -hm
  have := Int.le_of_dvd (by decide : (0:ℤ)<2) hd
  nlinarith

theorem reverse_patch {p a b i j : ℤ} (h : patch p (-a) (-b) i j) :
    patch p a b i j := by
  obtain ⟨m,hm,t,ht⟩ := h
  exact ⟨-m,by linear_combination -hm,-t,by linear_combination -ht⟩

theorem signed_lower {p : ℤ} (hp : 3 ≤ p) (ho : Odd p)
    {u v : ℤ} (hu : u=1 ∨ u= -1) (hv : v=1 ∨ v= -1) (i k : ℤ) :
    ¬ patch p u v i (i+4*p+p^2*k) := by
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
  · exact no_same hp ho i k
  · exact no_opposite hp i _
  · intro h
    apply no_opposite hp i (i+4*p+p^2*k)
    apply reverse_patch
    simpa only [neg_neg] using h
  · exact fun h => no_same hp ho i k (reverse_patch h)

end FieldShape
