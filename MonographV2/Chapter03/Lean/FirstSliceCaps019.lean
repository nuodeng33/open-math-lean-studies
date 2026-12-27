module
public import FirstSliceQuartet019
public import FirstSliceDirect019

/-! Reuse up to twelve already proved rows through one 64-bit table word.
The elaborator reconstructs a proposed value. Each use as a cell requires
either a whole-row identity or a separately verified monomial route. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 800000
set_option maxRecDepth 30000

def atOffset (w offset : ℕ) := Bundle.extract ExactPrefix.fiveMask offset w

theorem adopt {x : ℕ} (w offset : ℕ) (h : Good s x)
    (e : (Nat.blt x (B^33157) && Nat.beq (atOffset w offset) x) = true) :
    Good model (atOffset w offset) := by
  simp only [Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at e
  rw [e.2]
  exact retain h e.1

theorem masked (w offset : ℕ) :
    atOffset w offset &&& ExactPrefix.fiveMask = atOffset w offset := by
  simp only [atOffset, Bundle.extract, Nat.and_assoc, Nat.and_self]

theorem push {w offset : ℕ} {xs : List ℕ} (h : Good model (atOffset w offset))
    (hs : Four.ValidCells model xs) :
    Four.ValidCells model (atOffset w offset :: xs) :=
  Four.pushMask (s:=model) ExactPrefix.fiveMask_ok (masked w offset) h hs

def combine (values : List ℕ) : ℕ :=
  values.foldr (fun x z => x + (z <<< 5)) 0

def normalize (z : ℕ) : ℕ :=
  let a := Four.foldCell z mask5 mask6
  let b := (a &&& mask5) + ((a >>> 5) &&& mask5)
  let c := (b &&& mask5) + ((b >>> 5) &&& mask5)
  c - 31 * (((c + marks16) >>> 5) &&& marks16)

def proposed {M : Type → Type} [Monad M] (load : ℕ → M ℕ)
    (jobs : List (ℕ × List ℕ)) : M ℕ := do
  let mut z := 0
  for (word, labels) in jobs do
    let xs ← labels.mapM load
    z := z + Four.foldCell (Four.wave (Four.inflate word) xs) mask5 mask6
  return normalize z

#print axioms adopt
#print axioms push
end MultiplicationBudget.BReflection.TransferWide.System019.Enlarged.Dictionary
