import TraceScalar
import WindowTrace

open Polynomial AffineLift
noncomputable section
namespace TraceCost

open Matrix (trace)
open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

theorem rectangular (a : Matrix ι κ R) (b : Matrix κ ι R) (q : ℕ) :
    (a*b)^q * a = a * (b*a)^q := by
  induction q with
  | zero => rw [pow_zero,pow_zero,Matrix.one_mul,Matrix.mul_one]
  | succ q ih =>
    rw [pow_succ,Matrix.mul_assoc,Matrix.mul_assoc a b a,← Matrix.mul_assoc,ih,Matrix.mul_assoc,pow_succ]

theorem rectangular_trace (a : Matrix ι κ R) (b : Matrix κ ι R)
    {q : ℕ} (hq : 0 < q) :
    trace ((a*b)^q) = trace ((b*a)^q) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [pow_succ,← Matrix.mul_assoc,rectangular,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,pow_succ']

theorem anti_power {N : Matrix ι ι R} (hn : N*N = 0) (M : Matrix ι ι R) (q : ℕ) :
    (N*M+M*N)^q * N = (N*M)^q * N := by
  induction q with
  | zero => rw [pow_zero,pow_zero]
  | succ q ih =>
    rw [pow_succ,Matrix.mul_assoc,add_mul,Matrix.mul_assoc M N N,hn,mul_zero,add_zero,
      Matrix.mul_assoc,← Matrix.mul_assoc,ih,Matrix.mul_assoc,← Matrix.mul_assoc N M N,
      ← Matrix.mul_assoc,pow_succ]

theorem anti_trace {N : Matrix ι ι R} (hn : N*N = 0) (M : Matrix ι ι R)
    {q : ℕ} (hq : 0 < q) :
    trace ((N*M+M*N)^q) = trace ((N*M)^q) + trace ((N*M)^q) := by
  have hc : Commute (N*M+M*N) N := by
    change (N*M+M*N)*N = N*(N*M+M*N)
    rw [add_mul,mul_add,Matrix.mul_assoc M N N,← Matrix.mul_assoc N N M,hn,
      zero_mul,mul_zero,add_zero,zero_add,Matrix.mul_assoc]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [pow_succ,mul_add,Matrix.trace_add,← Matrix.mul_assoc,anti_power hn,
    ← Matrix.mul_assoc _ M N,Matrix.trace_mul_cycle _ M N,← (hc.pow_left n).eq,
    anti_power hn,Matrix.mul_assoc,pow_succ]

theorem sq_first {N : Matrix ι ι R} (hn : N*N = 0) (M Z : Matrix ι ι R) (t : R) :
    ∃ D : Matrix ι ι R,
      (N + t • (M + t • Z))^2 = t • ((N*M+M*N) + t • D) := by
  refine ⟨N*Z+Z*N+(M+t • Z)*(M+t • Z),?_⟩
  let U := M + t • Z
  calc
    (N + t • U)^2 = t • (N*U+U*N+t • (U*U)) := by
      rw [pow_two,add_mul,mul_add,hn,zero_add,mul_add,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_add,add_assoc]
    _ = _ := by
      simp only [U,mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,smul_add]
      abel

theorem top_pow {t : R} {q : ℕ} (ht : t^(q+1) = 0)
    (C D : Matrix ι ι R) (j : ℕ) :
    t^q • (C + t • D)^j = t^q • C^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_succ C,← Matrix.smul_mul,ih,mul_add,Matrix.mul_smul,
      ← Matrix.smul_mul,Matrix.smul_mul,smul_smul,← pow_succ',ht,zero_smul,zero_mul,add_zero]

/-- A noncommutative jet with arbitrary higher coefficients. -/
theorem top_trace {t : R} {q : ℕ} (hq : 0 < q) (ht : t^(q+1) = 0)
    {N : Matrix ι ι R} (hn : N*N = 0) (M Z : Matrix ι ι R) :
    trace ((N + t • (M + t • Z))^(2*q)) =
       t^q * (trace ((N*M)^q) + trace ((N*M)^q)) := by
  obtain ⟨D,he⟩ := sq_first hn M Z t
  rw [pow_mul,he,smul_pow,top_pow ht,Matrix.trace_smul,anti_trace hn M hq,smul_eq_mul]

end TraceCost
end
