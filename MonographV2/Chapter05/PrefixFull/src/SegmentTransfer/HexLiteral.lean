import Lean.Elab.Term

/-! Read long hexadecimal literals in small blocks and combine them
by shifts along a balanced binary tree. The resulting term is one
natural-number literal. No Boolean proof or equation is generated here. -/
namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.HexLiteral
open Lean Elab Term

private def digit (c : UInt8) : Option Nat :=
  if 48 ≤ c && c ≤ 57 then some (c.toNat-48)
  else if 97 ≤ c && c ≤ 102 then some (c.toNat-87)
  else if 65 ≤ c && c ≤ 70 then some (c.toNat-55)
  else none

private def shortBlock (bytes : ByteArray) (p n : Nat) : Option Nat := do
  let mut val : Nat := 0
  for i in [p:p+n] do
    let d ← digit bytes[i]!
    val := val*16 + d
  return val

private def block (bytes : ByteArray) (p n : Nat) : Nat → Option Nat
  | 0 => shortBlock bytes p n
  | k+1 => do
    if n ≤ 40 then return ← shortBlock bytes p n
    let m := n/2
    let a ← block bytes p (n-m) k
    let b ← block bytes (p+n-m) m k
    return (a <<< (4*m)) + b

private def hexValue (s : String) : Option Nat := do
  let bytes := s.toUTF8
  if bytes.size < 3 || bytes[0]! != 48 || bytes[1]! != 120 then return ← none
  block bytes 2 (bytes.size-2) 16

elab "bookHex% " s:str : term => do
  let some value := hexValue s.getString | throwError "invalid hexadecimal literal"
  return Lean.mkRawNatLit value

#print axioms hexValue
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.HexLiteral
