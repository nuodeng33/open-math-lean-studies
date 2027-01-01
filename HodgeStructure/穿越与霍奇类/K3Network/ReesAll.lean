import ReesSmith

namespace KSRees
open Matrix

variable {ι κ R : Type} [CommRing R] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

abbrev Width (ι κ : Type) := ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ⊕ (κ ⊕ κ)

/-- The change of frame, trace, last-layer error and pointwise correction. -/
theorem local_result (w e : R) (k : ℕ)
    (A B C D : Matrix ι ι R) (F G : Matrix κ κ R)
    (v u : Width ι κ → ℕ) (P L T S : Matrix (Width ι κ) (Width ι κ) R)
    (hm : ∀ i, v i ≤ k) (hf : admits v 0 (doubled ((restrict w A B)^2) F))
    (hg : admits v 0 (doubled (restrict w C D) G))
    (he : (4:R) * (A*D+B*C).trace = e)
    (hw : w^(2*(k+1))=0)
    (ha : change w v k (widen w A B F) = P * middle w u * T)
    (hl : L*P=1) (hs : T*S=1)
    (hc : ∀ x : R, w^k*x=0 → ∃ y, x = w^(k+1)*y) :
    let U := change w v k (widen w A B F)
    let H := change w v 0 (doubled (restrict w C D) G)
    let J := grade v (doubled ((restrict w A B)^2) F)
    (U*H).trace = w^(k+1)*e ∧ U^2 = w^(2*k+1) • J ∧ U^4 = 0 ∧
    (∃ X : Matrix (Width ι κ) (Width ι κ) R, (U+w^(k+1) • X)^2=0) := by
  dsimp only
  have herr := square_error w hm hf (widen_square w A B F) hw
  refine ⟨?_, herr, square_closes w _ _ herr hw,
          smith w k u _ P L T S _ ha hl hs herr hc⟩
  apply observe_one w hm hg
  rw [widen_trace,he]

omit [DecidableEq ι] in
theorem trace_repair (w : R) (A B C : Matrix ι ι R) (c : ℕ) :
    ((A+w^c • B)*C).trace = (A*C).trace+w^c*(B*C).trace := by
  rw [add_mul, Matrix.smul_mul, trace_add,trace_smul,smul_eq_mul]

theorem rotate (P : Matrix ι ι R) (hp : P*P=P)
    (z : R) (a : ℕ) (hz : z^a=1) : ((1 : Matrix ι ι R)+(z-1) • P)^a=1 := by
  have aux (n : ℕ) : ((1 : Matrix ι ι R)+(z-1) • P)^n=1+(z^n-1) • P := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,ih, add_mul,mul_add,mul_add,one_mul,one_mul,mul_one,
        Matrix.smul_mul,Matrix.mul_smul,hp,←mul_smul,add_assoc,
        ←add_smul, ←add_smul]
      congr 2
      rw [pow_succ]
      ring
  rw [aux,hz,sub_self,zero_smul,add_zero]

end KSRees