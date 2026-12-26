module
public import FirstSliceDirect019
public import FirstSliceRoute019C

/-! Precompute the layer masks. The shifts below use offsets in bits.
Every channel is certified against the original whole-word route. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Packet.Quick
set_option maxHeartbeats 1000000

def code (g : Layer) : ℕ × ℕ := (64*g.step,(B-1)*g.low)

def step (p : ℕ × ℕ) (x : ℕ) :=
  let y := (x ^^^ (x >>> p.1)) &&& p.2
  (x ^^^ y) ^^^ (y <<< p.1)

theorem step_eq (g : Layer) (x : ℕ) : step (code g) x = g.act x := by
  simp only [step,code,Layer.act,Layer.delta,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
    pow_mul,show 2^64=B from rfl]

def actions : List (ℕ × ℕ) → ℕ → ℕ
  | [],x => x
  | p::ps,x => actions ps (step p x)

theorem actions_eq (path : List Layer) (x : ℕ) :
    actions (path.map code) x=action path x := by
  induction path generalizing x with
  | nil => rfl
  | cons g gs ih => rw [List.map_cons,actions,step_eq,ih,action]

def Prepared (s : Scheme) (k mask : ℕ) (ps : List (ℕ × ℕ)) : Prop :=
  ∃ keep gs, Routes s k keep gs ∧ mask=(B-1)*keep ∧ ps=gs.map code

theorem prepared {s : Scheme} {k keep mask : ℕ} {gs : List Layer} {ps : List (ℕ × ℕ)}
    (h : Routes s k keep gs) (m : mask=(B-1)*keep) (d : ps=gs.map code) :
    Prepared s k mask ps := ⟨keep,gs,h,m,d⟩

theorem move {s : Scheme} {mark : ℕ} (hs : Valid s) (r : Ready s mark)
    {k mask : ℕ} {ps : List (ℕ × ℕ)} (h : Prepared s k mask ps)
    (b : ℕ) {a : ℕ} (h₀ : Good s a) (ha : a &&& mask = a)
    (hb : actions ps b = a) (hm : b &&& s.coeffMask = b) : Good s b := by
  obtain ⟨keep,gs,h,rfl,rfl⟩ := h
  rw [actions_eq] at hb
  exact Packet.move hs r h b h₀ ha hb hm

#print axioms step_eq
#print axioms actions_eq
#print axioms move
end MultiplicationBudget.BReflection.TransferWide.Packet.Quick

namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet

def proposeShift (pairs : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  compressRow (Quick.actions pairs.reverse (Short.expand stream stride v))

end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
