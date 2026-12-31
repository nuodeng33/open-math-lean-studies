import CubicSample

namespace CubicReturn

structure Major where
  a : ℝ
  b : ℝ
  c : ℝ

namespace Major

def val (m : Major) (z : ℝ) : ℝ := m.a + m.b*z + m.c*z^2

def OK (m : Major) : Prop :=
  0 ≤ m.a ∧ 0 ≤ m.c ∧ m.c ≤ m.b ∧ 4*m.a + m.c ≤ 2*m.b

noncomputable def next (m : Major) : Major :=
  ⟨m.b/4, (3*m.b+m.c)/4, m.a+3*m.c/4⟩

theorem step {m : Major} (h : m.OK) : m.next.OK := by
  obtain ⟨ha,hc,hu,hv⟩ := h
  simp only [OK,next]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem recurrence (m : Major) (z : ℝ) :
    m.next.val z = z^2*m.val z + (1-z)*(z+1/2)^2*(m.c*z+m.b) := by
  unfold next val
  ring

theorem dominates {m : Major} (hm : m.OK) {z : ℝ} (hl : -1 ≤ z) (hu : z ≤ 1) :
    z^2*m.val z ≤ m.next.val z := by
  rw [recurrence]
  apply le_add_of_nonneg_right
  obtain ⟨_,hc,hb,_⟩ := hm
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)) (by nlinarith)

noncomputable def row : ℕ → Major
  | 0 => ⟨0,1,0⟩
  | n+1 => (row n).next

theorem valid (n : ℕ) : (row n).OK := by
  induction n with
  | zero => norm_num [row,OK]
  | succ n ih => exact step ih

theorem hermite (n : ℕ) {z : ℝ} (hl : -1 ≤ z) (hu : z ≤ 1) :
    z^(2*n+1) ≤ (row n).val z := by
  induction n with
  | zero => simp [row,val]
  | succ n ih =>
    rw [show 2*(n+1)+1=2+(2*n+1) by omega,pow_add]
    exact (mul_le_mul_of_nonneg_left ih (sq_nonneg z)).trans (dominates (valid n) hl hu)

theorem hit (n : ℕ) {z : ℝ} (h : z=1 ∨ z= -1/2) :
    (row n).val z = z^(2*n+1) := by
  induction n with
  | zero => simp [row,val]
  | succ n ih =>
    rw [row,recurrence,ih,show 2*(n+1)+1=2+(2*n+1) by omega,pow_add]
    rcases h with h|h <;> rw [h] <;> ring

theorem formula (n : ℕ) :
    (row n).a + (row n).c/2 = (1-(1/4:ℝ)^n)/3 := by
  have h1 := hit n (z:=1) (Or.inl rfl)
  have h2 := hit n (z:= -1/2) (Or.inr rfl)
  rw [one_pow,val] at h1
  rw [pow_succ,pow_mul,show (-1/2:ℝ)^2=1/4 by norm_num,val] at h2
  linarith

end Major
end CubicReturn
