import ReesPower

namespace KSRees
open Matrix

variable {ι κ R : Type} [CommRing R]

def join (A : Matrix ι ι R) (B : Matrix κ κ R) :=
  fromBlocks A 0 0 B

def restrict (w : R) (A B : Matrix ι ι R) :=
  fromBlocks A (w • B) B A

def doubled (A : Matrix ι ι R) (F : Matrix κ κ R) :=
  join (join A A) (join F F)

variable [Fintype ι] [Fintype κ]

theorem mul_join (A C : Matrix ι ι R) (B D : Matrix κ κ R) :
    join A B * join C D = join (A*C) (B*D) := by
  simp [join,fromBlocks_multiply]

theorem trace_join (A : Matrix ι ι R) (B : Matrix κ κ R) :
    (join A B).trace = A.trace+B.trace := by
  rw [join, trace_fromBlocks]

theorem restrict_mul (w : R) (A B C D : Matrix ι ι R) :
    restrict w A B * restrict w C D =
      restrict w (A*C+w • (B*D)) (A*D+B*C) := by
  simp [restrict,fromBlocks_multiply,Matrix.mul_smul,Matrix.smul_mul,smul_add,add_comm]

theorem trace_odd (w : R) (A B C D : Matrix ι ι R) :
    (restrict w (w • B) A * restrict w C D).trace =
      w * ((A*D+B*C).trace + (A*D+B*C).trace) := by
  rw [restrict_mul, restrict, trace_fromBlocks, Matrix.smul_mul, ←smul_add,trace_smul]
  simp [smul_eq_mul,mul_add,add_comm]

variable [DecidableEq ι]

theorem restrict_square (w : R) (A B : Matrix ι ι R) :
    restrict w (w • B) A ^ 2 = w • (restrict w A B)^2 := by
  rw [pow_two,pow_two, restrict_mul, restrict_mul]
  simp [restrict,fromBlocks_smul,smul_add,add_comm]

def companion (w : R) (F : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks 0 (w • F) 1 0

theorem companion_square (w : R) (F : Matrix ι ι R) :
    companion w F ^ 2 = w • join F F := by
  simp [pow_two, companion,join,fromBlocks_multiply,fromBlocks_smul]

theorem companion_cancel (w : R) (F G : Matrix ι ι R) :
    (companion w F * join G G).trace = 0 := by
  simp [companion,join,fromBlocks_multiply,trace_fromBlocks]

variable [DecidableEq κ]

def widen (w : R) (A B : Matrix ι ι R) (F : Matrix κ κ R) :=
  let M := restrict w (w • B) A
  join (join M M) (companion w F)

theorem widen_square (w : R) (A B : Matrix ι ι R) (F : Matrix κ κ R) :
    widen w A B F ^ 2 = w • doubled ((restrict w A B)^2) F := by
  unfold widen
  dsimp only
  rw [pow_two, mul_join, ← pow_two (companion w F), companion_square,
      mul_join, ← pow_two, restrict_square]
  simp [doubled,join,fromBlocks_smul]

omit [DecidableEq ι] in
theorem widen_trace (w : R) (A B C D : Matrix ι ι R) (F G : Matrix κ κ R) :
    (widen w A B F * doubled (restrict w C D) G).trace =
      w * (4 * (A*D+B*C).trace) := by
  unfold widen doubled
  dsimp only
  rw [mul_join,trace_join,mul_join,trace_join,companion_cancel,add_zero,trace_odd,
      ← mul_add, ← two_mul, ← two_mul, ← mul_assoc (2:R)]
  norm_num

end KSRees