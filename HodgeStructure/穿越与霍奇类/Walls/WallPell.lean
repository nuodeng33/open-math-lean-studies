import WallLower

namespace FourTests

structure Pell (p q : ℤ) : Prop where
  pos : 0 < q
  lo : q ≤ 2*p
  hi : p ≤ q
  eqn : 2*p^2-q^2 = 1 ∨ 2*p^2-q^2 = -1

namespace Pell
variable {p q E : ℤ} (h : Pell p q)

theorem first : Pell 1 1 := by constructor <;> decide

include h in
theorem step : Pell (p+q) (2*p+q) := by
  have := h.pos
  have := h.lo
  have := h.hi
  constructor
  · omega
  · omega
  · omega
  · rcases h.eqn with he | he
    · right
      linear_combination -he
    · left
      linear_combination -he

include h in
theorem num_pos : 0 < p := by
  have := h.pos
  have := h.lo
  omega

def leftRow {p q : ℤ} (k : Pell p q) : Row (3*q) :=
  ⟨0, p, 0, 3*q-p, by omega, k.num_pos.le, by omega,
    by have := k.hi; have := k.pos; omega, by omega⟩

def rightRow {p q : ℤ} (k : Pell p q) : Row (3*q) :=
  ⟨q, p, p, 2*(q-p), k.pos.le, k.num_pos.le, k.num_pos.le,
    by have := k.hi; omega, by omega⟩

theorem necessary {u v : ℤ}
    (hf : 0 < cost h.leftRow .d u v)
    (hg : 0 < cost h.rightRow .d u v) :
    p + q ≤ |u| + |v| := by
  simp only [cost, A, B, leftRow, rightRow] at hf hg
  have ha : 1 ≤ -2*p*u-q*v := by
    have h0 : 0 < -2*p*u-q*v := by linarith only [hf]
    omega
  have hb : 1 ≤ 2*(q-p)*u+(2*p-q)*v := by
    have h0 : 0 < 2*(q-p)*u+(2*p-q)*v := by linarith only [hg]
    omega
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h.hi)
  have h2 := mul_le_mul_of_nonneg_left hb h.num_pos.le
  have h3 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h.lo)
  have h4 := mul_le_mul_of_nonneg_left hb h.pos.le
  have hv : q ≤ (2*p^2-q^2)*v := by linarith only [h1,h2]
  have hu : 2*p ≤ -2*(2*p^2-q^2)*u := by linarith only [h3,h4]
  simp only [abs_eq_max_neg]
  rcases h.eqn with he|he <;> rw [he] at hu hv <;> omega

theorem before (he : E < p+q) : Pass h.leftRow h.rightRow E := by
  intro j u v hs
  cases j with
  | a => left; simp [cost, A, B, leftRow]
  | b =>
    simp only [cost, A, B, leftRow, rightRow]
    by_contra! hf
    linarith only [hf.1, hf.2]
  | c => right; simp [cost, A, B, rightRow]; linarith
  | d =>
    by_contra! hf
    exact he.not_ge ((h.necessary hf.1 hf.2).trans hs)

theorem witness : ∃ u v : ℤ, |u|+|v| = p+q ∧
    cost h.leftRow .d u v = 3 ∧ cost h.rightRow .d u v = 3 := by
  have hp := h.num_pos
  have hq := h.pos
  rcases h.eqn with he|he
  · refine ⟨-p,q,by simp only [abs_eq_max_neg]; omega, ?_, ?_⟩ <;>
      simp only [cost, A, B, leftRow, rightRow] <;> linarith only [he]
  · refine ⟨p,-q,by simp only [abs_eq_max_neg]; omega, ?_, ?_⟩ <;>
      simp only [cost, A, B, leftRow, rightRow] <;> linarith only [he]

theorem first_failure : Pass h.leftRow h.rightRow E ↔ E < p+q := by
  refine ⟨fun ok => ?_, h.before⟩
  obtain ⟨u,v,hs,ha,hb⟩ := h.witness
  by_contra! h'
  have he := ok .d u v (hs.le.trans h')
  omega

theorem cover_nat (e : ℕ) :
    ∃ p q : ℤ, Pell p q ∧ q ≤ 2*(e+1:ℤ) ∧ (e+1:ℤ) < p+q := by
  induction e with
  | zero => exact ⟨1,1,first,by decide,by decide⟩
  | succ e ih =>
    obtain ⟨p,q,hp,hq,he⟩ := ih
    by_cases hz : (e+2:ℤ) < p+q
    · exact ⟨p,q,hp,by omega,by omega⟩
    · have := hp.num_pos
      have := hp.pos
      exact ⟨p+q,2*p+q,hp.step,by omega,by omega⟩

end Pell

theorem linear_bounds {E : ℤ} (he : 0 < E) :
    (∃ H : ℤ, 0 < H ∧ H ≤ 6*E ∧ ∃ w p : Row H, Pass w p E) ∧
    (∀ H : ℤ, 0 < H → ∀ w p : Row H, Pass w p E → E < 4*H) := by
  refine ⟨?_, fun _ hH _ _ ok => lower ok hH⟩
  obtain ⟨p,q,h,hq,hp⟩ := Pell.cover_nat (E-1).toNat
  have := h.pos
  exact ⟨3*q, by omega, by omega, h.leftRow, h.rightRow, h.before (by omega)⟩

theorem no_permanent_pair {H : ℤ} (hH : 0 < H) (w p : Row H) :
    ¬ (∀ E, 0 < E → Pass w p E) := by
  intro h
  exact (lt_irrefl _) (lower (h (4*H) (by omega)) hH)

def row1 : Row 6 := ⟨0,2,0,4,by decide,by decide,by decide,by decide,by decide⟩
def row2 : Row 6 := ⟨2,2,2,0,by decide,by decide,by decide,by decide,by decide⟩
def row3 : Row 6 := ⟨2,2,1,1,by decide,by decide,by decide,by decide,by decide⟩

theorem permanent_three (j : Wall) (u v : ℤ) :
    cost row1 j u v ≤ 0 ∨ cost row2 j u v ≤ 0 ∨ cost row3 j u v ≤ 0 := by
  cases j <;> simp only [cost, A, B, row1, row2, row3] <;> omega

end FourTests
