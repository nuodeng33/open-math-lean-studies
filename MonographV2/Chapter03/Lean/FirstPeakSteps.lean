import FirstPeakInteger
import SixthRatJetLiteral

/-! Sparse integer elimination. A step is allowed to cancel a nonzero
integer and a power of the sixth pivot, only after a full exact check
of the relation on the preceding rows. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Integer
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000

structure Reference where
  index : ℕ
  monomial : ℕ
  factor : ℤ

structure Step where
  row : IP
  power : ℕ
  factor : ℤ
  refs : List Reference

def fetch : List IP → ℕ → IP
  | [],_ => []
  | p::_,0 => p
  | _::r,n+1 => fetch r n

def uses (pool : List IP) : List Reference → List IP
  | [] => []
  | m::r => shift m.monomial m.factor (fetch pool m.index)::uses pool r

def targetKey (s : Step) := s.power*64^8

def good (pool : List IP) (s : Step) : Bool :=
  safe s.row && decide (s.factor≠0) && decide (s.power<64) &&
  mkeyExpsLe 43 31 (targetKey s) && s.refs.all (fun r => mkeyExpsLe 43 31 r.monomial) &&
  decide (collect 10 (shift (targetKey s) s.factor s.row::uses pool s.refs)=[])

def accepted : List IP → List Step → Bool
  | _,[] => true
  | pool,s::rest => good pool s && accepted (s.row::pool) rest

def appendRows : List IP → List Step → List IP
  | pool,[] => pool
  | pool,s::rest => appendRows (s.row::pool) rest

variable {K : Type} [Field K] (x : ℕ → K)
def Known (pool : List IP) := ∀ p ∈ pool, safe p=true ∧ read x p=0

theorem Known.cons {x : ℕ → K} {pool : List IP} (h : Known x pool)
    {p : IP} (hp : safe p=true) (he : read x p=0) : Known x (p::pool) := by
  intro a hi
  rcases List.mem_cons.mp hi with rfl|h'
  · exact ⟨hp,he⟩
  exact h _ h'

theorem fetched : ∀ (pool : List IP) (j : ℕ), Known x pool →
    safe (fetch pool j)=true ∧ read x (fetch pool j)=0
  | [],_,_ => ⟨rfl,rfl⟩
  | _::_,0,h => h _ List.mem_cons_self
  | p::q,j+1,h => fetched q j (fun t ht => h t (List.mem_cons_of_mem p ht))

theorem read_uses {pool : List IP} (h : Known x pool) :
    ∀ l : List Reference, l.all (fun r => mkeyExpsLe 43 31 r.monomial)=true →
    read x (uses pool l).flatten=0
  | [],_ => rfl
  | m::l,e => by
    rw [List.all_cons,Bool.and_eq_true] at e
    obtain ⟨a,b⟩ := fetched x pool m.index h
    rw [uses,List.flatten_cons,read_append,read_shift _ e.1 _ _ a,b,mul_zero,zero_add,
      read_uses h l e.2]

variable [CharZero K] (unit : x 8≠0)
include unit
theorem single_step {pool : List IP} (h : Known x pool) (s : Step) (hs : good pool s=true) :
    Known x (s.row::pool) := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := hs
  have t := read_collect x 10 (shift (targetKey s) s.factor s.row::uses pool s.refs)
  rw [f,read,List.flatten_cons,read_append,read_uses x h _ e,add_zero,read_shift _ d _ _ a,
    targetKey,evalMKey_single x _ c 43 0 8 (by decide)] at t
  have nz : (s.factor:K)*x (0+8)^s.power≠0 := mul_ne_zero (Int.cast_ne_zero.mpr b)
    (pow_ne_zero _ unit)
  exact h.cons a ((mul_eq_zero.mp t.symm).resolve_left nz)

theorem check : ∀ (pool : List IP) (proof : List Step),
    Known x pool → accepted pool proof=true → Known x (appendRows pool proof)
  | _,[],h,_ => h
  | pool,s::r,h,e => by
    rw [accepted,Bool.and_eq_true] at e
    exact check (s.row::pool) r (single_step x unit h s e.1) e.2

#print axioms fetched
#print axioms read_uses
#print axioms single_step
#print axioms check
end MultiplicationBudget.BReflection.GeometricMass.Peak.Integer
