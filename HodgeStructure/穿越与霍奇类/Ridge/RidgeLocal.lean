import RidgeBasis

namespace Ridge
open Finset

def valid (p : ℤ) (a : ℚ) : Prop := ∃ d z : ℤ, ¬p ∣ d ∧ (d:ℚ)*a = z

variable {p : ℤ} {a b : ℚ}

theorem valid_zero (hp : Prime p) : valid p 0 :=
  ⟨1,0,fun h => hp.not_isUnit (isUnit_iff_dvd_one.mpr h),by simp⟩

theorem valid_plus (hp : Prime p) (ha : valid p a) (hb : valid p b) :
    valid p (a+b) := by
  obtain ⟨d,x,hd,he⟩ := ha
  obtain ⟨e,y,hu,hy⟩ := hb
  refine ⟨d*e,e*x+d*y,fun h => (hp.dvd_or_dvd h).elim hd hu,?_⟩
  push_cast
  rw [←he,←hy]
  ring

theorem valid_sum (hp : Prime p) (f : ℕ → ℚ) (s : Finset ℕ)
    (h : ∀ i ∈ s, valid p (f i)) : valid p (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using valid_zero hp
  | @insert a s ha ih =>
    rw [sum_insert ha]
    exact valid_plus hp (h a (mem_insert_self _ _))
      (ih fun i hi => h i (mem_insert_of_mem hi))

theorem avoid_prod (hp : Prime p) (f : ℕ → ℤ) (s : Finset ℕ)
    (h : ∀ i ∈ s, ¬ p ∣ f i) : ¬ p ∣ ∏ i ∈ s, f i := by
  intro hd
  obtain ⟨i,hi,he⟩ := (hp.dvd_finsetProd_iff f).mp hd
  exact h i hi he

end Ridge
