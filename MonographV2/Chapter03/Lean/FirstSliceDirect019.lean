module
public import FirstSliceCached019

/-! Direct cells for rows with precomputed numeral entries.
The smallness of each entry is checked once when its group is assembled.
Later applications of a group read the unmasked natural numbers. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 700000

theorem directPush {x : ℕ} {xs : List ℕ} (hm : x &&& cap16 = x)
    (hg : Good s (Short.expand stream stride x)) (hr : Short.Bank s stream stride xs) :
    Short.Bank s stream stride (x::xs) := by
  have hp : Good s (Short.expand stream stride (x &&& cap16)) := by rw [hm]; exact hg
  have hz := Short.push (x:=x) slots_ok hp hr
  rw [hm] at hz
  exact hz

/-! Candidate reconstruction for faster elaboration. No equality about
a reconstructed vector is assumed. Issued vector literals must pass the
same full-row check as every other input to the arithmetic trace. -/
def compressRow (z : ℕ) : ℕ :=
  let m := 31*stream
  (z &&& m) + (((z >>> stride) &&& m) <<< 16) +
    (((z >>> (2*stride)) &&& m) <<< 32) + (((z >>> (3*stride)) &&& m) <<< 48)

def shiftedRow (path : List Layer) (v : ℕ) : ℕ :=
  compressRow (action path.reverse (Short.expand stream stride v))

def residueRow (z : ℕ) : ℕ :=
  let m := 31*marks
  let s := (z &&& m) + ((z >>> 5) &&& m) + ((z >>> 10) &&& m) +
    ((z >>> 15) &&& m) + ((z >>> 20) &&& m) + ((z >>> 25) &&& m)
  let r := (s &&& m) + ((s >>> 5) &&& m)
  let c := (r &&& m) + ((r >>> 5) &&& m)
  compressRow (c - 31 * (((c+marks) >>> 5) &&& marks))

def initialCells : Array ℕ :=
  (fixedCells0 ++ fixedCells1 ++ fixedCells2 ++ fixedCells3 ++ [
    (rawv50 &&& cap16),
    (rawt206 &&& cap16),
    (rawt207 &&& cap16),
    (rawv51 &&& cap16),
    (rawt208 &&& cap16),
    (rawv52 &&& cap16),
    (rawt209 &&& cap16),
    (rawt210 &&& cap16),
    (rawv53 &&& cap16),
    (rawt211 &&& cap16),
    (rawt212 &&& cap16),
    (rawv54 &&& cap16),
    (rawt213 &&& cap16),
    (rawt214 &&& cap16),
    (rawv55 &&& cap16),
    (rawt215 &&& cap16),
    (rawt216 &&& cap16),
    (rawv56 &&& cap16),
    (rawt217 &&& cap16),
    (rawv57 &&& cap16),
    (rawt218 &&& cap16),
    (rawt219 &&& cap16),
    (rawv58 &&& cap16),
    (rawt220 &&& cap16),
    (rawt221 &&& cap16),
    (rawt222 &&& cap16),
    (rawt223 &&& cap16),
    (rawv59 &&& cap16),
    (rawt224 &&& cap16),
    (rawt225 &&& cap16),
    (rawv60 &&& cap16)]).toArray

theorem initial_size : initialCells.size = 287 := by decide +kernel

def proposedRow {M : Type → Type} [Monad M] (fetch : ℕ → M ℕ)
    (codes : List (ℕ × ℕ)) : M ℕ := do
  let mut total := 0
  for (code,bank) in codes do
    let mut v := code
    let mut x := 0
    for i in [0:64] do
      if v == 0 then break
      let c := v % 32
      if c != 0 then
        let w ← fetch (bank*64+i)
        x := c*w+x
      v := v/32
    total := total + Short.expand stream stride x
  return residueRow total

theorem restored_input :
    compressRow v0 = rawv0 &&& cap16 := by decide +kernel

theorem reduced_input : residueRow (32*v0) = rawv0 &&& cap16 := by decide +kernel

#print axioms initial_size
#print axioms restored_input
#print axioms reduced_input
#print axioms directPush
end MultiplicationBudget.BReflection.TransferWide.System019.ExactPrefix
