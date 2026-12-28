module

public import AffineB.Tail

/-! A polynomial identity for every ordered source, including the singular prefix, before passing to function fields. -/
@[expose] public section
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

variable {K : Type} [Field K]

def inputE (s : Source K) (t : TailIn K) := s.Q + low t.e + t.g • octRaw s.o
def inputT (s : Source K) (t : TailIn K) := low t.t + t.w • octRaw s.o + s.c₀ • s.Q
def oldRead (s : Source K) (t : TailIn K) :=
  C t.c + low t.r + t.m • octRaw s.o + t.n • s.Q

def value (s : Source K) (t : TailIn K) :=
  (inputE s t * s.J + inputT s t) * s.B + oldRead s t + s.d₀ • (inputE s t * s.J)

def output (p : Prefix K) (t : TailOut K) :=
  p.last * (p.octic * (p.last + t.α • p.octic + (low t.u + C t.u₀)) +
    (low t.v + C t.v₀)) + t.β • p.octic + low t.r + C t.r₀

lemma full_identity (s : Source K) (t : TailIn K) :
    output (prefixData s) (convert s t) = value s t := by
  rw [output,octic_eq,last_eq]
  simp only [convert,value,inputE,inputT,oldRead,Source.B,Source.J,map_sub,map_smul,
    smul_eq_C_mul,map_mul]
  ring

theorem complete_identity [CharZero K] (p : Prefix K) (t : TailOut K) (h : p.h ≠ 0) :
    value (backwards p) (undo (backwards p) t) = output p t := by
  rw [←full_identity,back_prefix p h,convert_undo]

end
end MultiplicationBudget.AffineB
