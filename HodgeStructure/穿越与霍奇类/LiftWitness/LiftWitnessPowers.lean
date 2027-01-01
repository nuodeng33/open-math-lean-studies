import LiftWitnessTests

namespace LiftWitness

variable {D G I : Type*} [AddCommGroup D] [AddCommGroup G] (r : Reading D G I)

def seqAt {Z : Type*} [AddCommGroup Z] (f : Z →+ Z) (z : Z) (n : ℕ) :=
  f^[n] z

theorem seq_step {Z : Type*} [AddCommGroup Z] (f : Z →+ Z) (z : Z) (n : ℕ) :
    seqAt f z (n+1) = f (seqAt f z n) :=
  Function.iterate_succ_apply' f n z

theorem raw_iter {Z : Type*} [AddCommGroup Z] (f : Z →+ Z) (z : Z) (c : ℕ)
    (hz : f z = c • z) (n : ℕ) : seqAt f z n = (c^n) • z := by
  induction n with
  | zero => simp [seqAt]
  | succ n ih => rw [seq_step,ih,map_nsmul,hz,← mul_nsmul,pow_succ']

theorem read_iter (z : D) (n : ℕ) (i : I) :
    r.test i (seqAt r.step z n) = (r.factor i ^ n) • r.test i z := by
  induction n with
  | zero => simp [seqAt]
  | succ n ih => rw [seq_step,r.action,ih,← mul_nsmul,pow_succ]

theorem low_torsion (z : D) (hz : FiniteOrder z) : r.step z = (2:ℕ) • z := by
  obtain ⟨n,hn,he⟩ := hz
  apply r.low
  intro i
  apply r.reg _ n hn
  rw [← map_nsmul,he,map_zero]

end LiftWitness
