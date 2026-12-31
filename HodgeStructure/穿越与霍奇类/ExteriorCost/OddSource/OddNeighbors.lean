import OddStrict

namespace OddSource

theorem compress {a b u l c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : Word {a,b} u l c) :
    ∃ x y : ℤ, a*x+b*y=u ∧ |x|+|y| ≤ l ∧ a*|x|+b*|y| ≤ c := by
  induction hu with
  | empty => exact ⟨0,0,by simp⟩
  | @term d hd k =>
    rcases (show d = a ∨ d = b from hd) with rfl|rfl
    · exact ⟨k,0,by simp⟩
    · exact ⟨0,k,by simp⟩
  | @join u v i j c d _ _ hu hv =>
    obtain ⟨x,y,he,hl,hw⟩ := hu
    obtain ⟨x',y',he',hl',hw'⟩ := hv
    have h1 := abs_add_le x x'
    have h2 := abs_add_le y y'
    refine ⟨x+x',y+y',by rw [mul_add,mul_add]; omega,by omega,?_⟩
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

def neighbors (q : ℤ) : Set ℤ := {2*q-1, 2*q+1}

theorem jointMinimum {x y q : ℤ} (hq : 1 ≤ q)
    (he : (2*q-1)*x+(2*q+1)*y = 1) :
    q ≤ |x| ∧ q-1 ≤ |y| ∧ (|x| = q → x = q ∧ y = 1-q) := by
  have hx : 2*x = (2*q+1)*(x+y)-1 := by linarith
  have hy : 2*y = 1-(2*q-1)*(x+y) := by linarith
  by_cases hzero : x+y=0
  · rw [hzero,mul_zero] at hx
    omega
  by_cases hp : 1 < x+y
  · have h1 := mul_le_mul_of_nonneg_left (show 2 ≤ x+y by omega)
      (show 0 ≤ 2*q+1 by omega)
    have h2 := mul_le_mul_of_nonneg_left (show 2 ≤ x+y by omega)
      (show 0 ≤ 2*q-1 by omega)
    rw [abs_of_nonneg (show 0 ≤ x by omega), abs_of_nonpos (show y ≤ 0 by omega)]
    omega
  by_cases ho : x+y=1
  · rw [ho,mul_one] at hx hy
    rw [abs_of_nonneg (show 0 ≤ x by omega), abs_of_nonpos (show y ≤ 0 by omega)]
    omega
  · have h1 := mul_le_mul_of_nonneg_left (show x+y ≤ -1 by omega)
      (show 0 ≤ 2*q+1 by omega)
    have h2 := mul_le_mul_of_nonneg_left (show x+y ≤ -1 by omega)
      (show 0 ≤ 2*q-1 by omega)
    rw [abs_of_nonpos (show x ≤ 0 by omega), abs_of_nonneg (show 0 ≤ y by omega)]
    omega

theorem lowerNeighbors {q l w : ℤ} (hq : 1 ≤ q) (h : Word (neighbors q) 1 l w) :
    2*q-1 ≤ l ∧ 4*q^2-2*q-1 ≤ w := by
  obtain ⟨x,y,he,hl,hw⟩ := compress (a:=2*q-1) (b:=2*q+1)
    (by omega) (by omega) h
  obtain ⟨hx,hy,_⟩ := jointMinimum hq he
  exact ⟨by omega, by nlinarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*q-1 by omega),
    mul_le_mul_of_nonneg_left hy (show 0 ≤ 2*q+1 by omega)]⟩

theorem reachNeighbors {q : ℤ} (hq : 1 ≤ q) :
    Word (neighbors q) 1 (2*q-1) (4*q^2-2*q-1) := by
  have ha : 2*q-1 ∈ neighbors q := Or.inl rfl
  have hb : 2*q+1 ∈ neighbors q := Or.inr rfl
  have h := Word.join (Word.term ha q) (Word.term hb (1-q))
  rw [abs_of_nonneg (show 0 ≤ q by omega), abs_of_nonpos (show 1-q ≤ 0 by omega),
    show (2*q-1)*q+(2*q+1)*(1-q)=1 by ring, show q+(-(1-q))=2*q-1 by ring,
    show (2*q-1)*q+(2*q+1)*(-(1-q))=4*q^2-2*q-1 by ring] at h
  exact h

end OddSource
