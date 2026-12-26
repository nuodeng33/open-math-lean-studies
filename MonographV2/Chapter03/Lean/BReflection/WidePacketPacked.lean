module
public import BReflection.WidePacketBridge

/-! Group combinations over fixed tables to avoid rebuilding the same proof
of each input vector in every row. Packing only abbreviates the numeral, and
the expanded value is checked exactly by the existing bounded arithmetic. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 1200000

def bank (s : Scheme) (vs : List ℕ) : Prop := ∀ v ∈ vs, Good s v

theorem empty (s : Scheme) : bank s [] := by
  intro v hv
  cases hv

theorem entry {s : Scheme} {v : ℕ} {vs : List ℕ} (h : Good s v) (hs : bank s vs) :
    bank s (v :: vs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs _ hx

def sumBlock (width code : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | v::vs =>
    if Nat.beq code 0 then (0,0) else
    let c := code % width
    let old := sumBlock width (code/width) vs
    if Nat.beq c 0 then old else (c*v+old.1, c*U+old.2)

theorem block {s : Scheme} (width code : ℕ) {vs : List ℕ} (h : bank s vs) :
    Partial s (sumBlock width code vs).1 (sumBlock width code vs).2 := by
  induction vs generalizing code with
  | nil => exact partial_zero s
  | cons v vs ih =>
    have hv := h _ List.mem_cons_self
    have ht : bank s vs := fun z hz => h z (List.mem_cons_of_mem _ hz)
    have ho := ih (code/width) ht
    simp only [sumBlock]
    split
    · exact partial_zero s
    · split
      · exact ho
      · exact add (code%width) hv ho

theorem join {s : Scheme} {x y u v : ℕ} (hx : Partial s x u) (hy : Partial s y v) :
    Partial s (x+y) (u+v) := by
  intro hc
  obtain ⟨ha,h₁⟩ := hx (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
  obtain ⟨hb,h₂⟩ := hy (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hc)
  have hh : 1*u+v < B := by simpa only [one_mul] using hc
  refine ⟨by simpa only [one_mul] using bound_muladd 1 ha hb hh, ?_⟩
  intro A _ hp vals h
  have hz := dot_muladd (s.basis vals) s.dim 1 ha hb hh
  rw [one_mul,h₁ hp vals h,h₂ hp vals h,mul_zero,zero_add] at hz
  exact hz

def inflate5 (step mask code : ℕ) : ℕ :=
  (code &&& mask) +
  (((code >>> 5) &&& mask) <<< (step*1)) +
  (((code >>> 10) &&& mask) <<< (step*2)) +
  (((code >>> 15) &&& mask) <<< (step*3)) +
  (((code >>> 20) &&& mask) <<< (step*4)) +
  (((code >>> 25) &&& mask) <<< (step*5)) +
  (((code >>> 30) &&& mask) <<< (step*6)) +
  (((code >>> 35) &&& mask) <<< (step*7)) +
  (((code >>> 40) &&& mask) <<< (step*8)) +
  (((code >>> 45) &&& mask) <<< (step*9)) +
  (((code >>> 50) &&& mask) <<< (step*10)) +
  (((code >>> 55) &&& mask) <<< (step*11))

def inflate14 (step mask code : ℕ) : ℕ :=
  (code &&& mask) +
  (((code >>> 14) &&& mask) <<< (step*1)) +
  (((code >>> 28) &&& mask) <<< (step*2)) +
  (((code >>> 42) &&& mask) <<< (step*3))

#print axioms block
#print axioms join
end MultiplicationBudget.BReflection.TransferWide.Packet
