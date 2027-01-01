import BlockTraceUnit

namespace BlockTrace

variable {R : Type*} [CommRing R] {w S : R}

theorem binomial2 (x : R) (a : ℕ) :
    ∃ v : R, (1+x)^a = 1+x*((a:R)+x*v) := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | succ a ha =>
    obtain ⟨v,hv⟩ := ha
    exact ⟨v + a + x*v, by rw [pow_succ,hv,Nat.cast_succ]; ring⟩

def power (a b : ℕ) (w S : R) := w^b*(1+w^((a-2)*b+1)*S)

theorem power_at (hw : Small w) (a b : ℕ) :
    At w b (power a b w S) := by
  have h := at_leading (i:= (a-2)*b+1) hw S (by omega)
  obtain ⟨u,hu,h⟩ := h
  rw [pow_zero,one_mul] at h
  exact ⟨_,hu,by rw [power,h]⟩

theorem delta_at (hw : Small w) (hs : IsUnit S) {a : ℕ} (ha : 2 ≤ a)
    (hu : IsUnit (a:R)) (b : ℕ) :
    At w ((2*a-2)*b+1) (power a b w S ^ a - w^(a*b)) := by
  let l := (a-2)*b+1
  obtain ⟨v,hv⟩ := binomial2 (w^l*S) a
  have h : IsUnit ((a:R)+w^l*S*v) := by
    rw [show l = (a-2)*b+1 from rfl,pow_succ',mul_assoc,mul_assoc]
    exact add_later hw hu _
  have q : (2*a-2)*b+1 = b*a+l := by
    unfold l
    rw [show 2*a-2=a+(a-2) by omega]
    ring
  refine ⟨_,hs.mul h,?_⟩
  change (w^b*(1+w^l*S))^a - w^(a*b) = _
  rw [mul_pow, ← pow_mul, hv, q,pow_add,Nat.mul_comm a b]
  ring

theorem add_unit_nil (n : R) (hn : IsNilpotent n) (w : R) (b : ℕ) :
    IsUnit (1+w^(b-2)*n) := by
  rw [mul_comm]
  exact nil_small hn _

end BlockTrace
