import KSFinalSfOrient

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

def tip (f : Value a) (k : Key a) := ∀ j, Up k j → f j=0

def paint (t : Value a) (k : Key a) (b : Bool) : Value a :=
  fun i => if k=i then multiplier b else t i

variable {k i : Key a} {f t : Value a} {b : Bool}

theorem color_square (b : Bool) : multiplier b*multiplier b=1 := by
  cases b <;> simp [multiplier]

theorem color_abs (b : Bool) : |multiplier b|=1 := by cases b <;> simp [multiplier]

theorem color_fit (z : ℤ) (b : Bool) (hn : |z|≤1) (he : z≠multiplier b) :
    |z+multiplier b|≤1 := by
  cases b <;> simp only [multiplier,abs_eq_max_neg,ite_true,ite_false,Bool.false_eq_true] at * <;>
    omega

theorem color_inj (s b : Bool) (h : multiplier s=multiplier b) : s=b := by
  cases s <;> cases b <;> simp [multiplier] at *

theorem paint_self (t : Value a) (k : Key a) (b : Bool) : paint t k b k=multiplier b := by
  simp [paint]

theorem paint_other (t : Value a) (h : k≠i) (b : Bool) : paint t k b i=t i := by
  simp [paint,h]

def clear (t : Value a) (k : Key a) (b : Bool) := ∀ i, Up i k → t i≠multiplier b

theorem paint_test (ht : Test t) (ha : Aligned f t) (hz : tip f k) (hd : clear t k b) :
    Test (paint t k b) := by
  constructor
  · intro j
    by_cases h : k=j
    · subst j
      rw [paint_self,color_abs]
    rw [paint_other _ h]
    exact ht.1 j
  intro i j h
  by_cases he : k=i
  · subst i
    rw [paint_self,paint_other _ h.ne,sign_zero ht ha (hz j h),add_zero,color_abs]
  rw [paint_other _ he]
  by_cases hj : k=j
  · subst j
    rw [paint_self]
    exact color_fit _ _ (ht.1 i) (hd i h)
  rw [paint_other _ hj]
  exact ht.2 i j h

theorem paint_aligned (ha : Aligned f t) (hk : favors b (f k)) :
    Aligned f (paint t k b) := by
  intro i s hs
  by_cases h : k=i
  · subst i
    rw [paint_self] at hs
    rwa [← color_inj _ _ hs]
  rw [paint_other _ h] at hs
  exact ha i s hs

end Surface
end
end KSFinal
