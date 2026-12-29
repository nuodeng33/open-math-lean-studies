import CubicTrace

namespace CubicBlocks

def side (k : ℤ) : ℤ := max k (-1-k)

structure Admits (t a b c k : ℤ) : Prop where
  sum : a+b+c = 0
  quad : a*a+a*b+b*b = k*(k+1)
  ca : side k + a ≤ t
  cb : side k + b ≤ t
  cc : side k + c ≤ t

variable {t a b c k : ℤ}

theorem sideFacts (k : ℤ) :
    0 ≤ side k ∧ side k * (side k + 1) = k*(k+1) ∧ |2*k+1| = 2 * side k + 1 := by
  unfold side
  cases le_total k (-1-k) with
  | inl h =>
    rw [max_eq_right h]
    exact ⟨by omega, by ring, by rw [abs_eq_max_neg]; omega⟩
  | inr h =>
    rw [max_eq_left h]
    exact ⟨by omega, rfl, by rw [abs_eq_max_neg]; omega⟩

theorem getNorm (hc : a+b+c=0) (h : Valid (form t a b c k) (2+3*t)) :
    Admits t a b c k := by
  have e := h.aug 0 0 1
  norm_num [err, Matrix.mul_apply, Fin.sum_univ_three, form] at e
  have p := h.pos 0 1
  have q := h.pos 1 0
  have r := h.pos 1 2
  have s := h.pos 2 1
  have u := h.pos 2 0
  have v := h.pos 0 2
  simp [form] at p q r s u v
  refine ⟨hc,?_,?_,?_,?_⟩
  · rw [show c = -a-b by omega] at e
    linarith
  all_goals unfold side; omega

theorem allowed (h : Admits t a b c k) (i j : Slot) : 0 ≤ form t a b c k i j := by
  have ha := h.ca
  have hb := h.cb
  have hc := h.cc
  have hp := (sideFacts k).1
  unfold side at *
  fin_cases i <;> fin_cases j <;> simp [form] <;> omega

theorem constantErr (h : Admits t a b c k) (i j : Slot) :
    err (form t a b c k) i j = 3*t^2 + 3*t + 1 := by
  have h1 := h.sum
  have h2 := h.quad
  rw [show c = -a-b by omega]
  fin_cases i <;> fin_cases j <;>
    norm_num [err, Matrix.mul_apply, Fin.sum_univ_three, form] <;> linarith

theorem build (h : Admits t a b c k) : Valid (form t a b c k) (2+3*t) := by
  have h1 := h.sum
  refine ⟨allowed h, ?_, ?_, fun i j k => (constantErr h i j).trans (constantErr h i k).symm⟩
  all_goals intro i; fin_cases i <;> simp [form,Fin.sum_univ_three] <;> omega

theorem classification {M : Block} {d : ℤ} :
    Valid M d ↔ ∃ (t : ℕ) (a b c k : ℤ), d = 2 + 3*(t : ℤ) ∧
      M = form t a b c k ∧ Admits t a b c k := by
  constructor
  · intro h
    obtain ⟨t, rfl⟩ := residue h
    obtain ⟨a,b,c,k,hc,rfl⟩ := recover h
    exact ⟨t,a,b,c,k,rfl,rfl,getNorm hc h⟩
  · rintro ⟨t,a,b,c,k,rfl,rfl,h⟩
    exact build h

end CubicBlocks
