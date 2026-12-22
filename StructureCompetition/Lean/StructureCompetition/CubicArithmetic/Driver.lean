module

public meta import StructureCompetition.CubicArithmetic.DyadicOracle
public import StructureCompetition.CubicArithmetic.DyadicOracle

/-!
# Command-line front end

Run with `lake env lean --run StructureCompetition/CubicArithmetic/Driver.lean [--dyadic] n t b w [budget]`
The optional flag selects the integer interval algorithm of cubic_menu.py..
The proof of solve_game starts at typed numeric inputs. String parsing
and output formatting are tested separately by check_cubic_lean.py.
-/
@[expose] public section

open StructureCompetition.CubicArithmetic StructureCompetition.CubicMenus

namespace StructureCompetition.CubicArithmetic

def parseFraction (s : String) : Option ℚ := do
  match s.splitOn "/" with
  | [x] => return (← x.toNat?)
  | [x,y] =>
    let d ← y.toNat?
    guard (0 < d)
    return ((← x.toNat?) : ℚ) / d
  | _ => none

def answer (dyadic extra : Bool) (args : List String) : Option String := do
  let sn :: st :: sb :: sw :: rest := args | none
  let n ← sn.toNat?
  let t ← match st with
    | "1" => some Exponent.one
    | "2" => some Exponent.two
    | _ => none
  let b ← parseFraction sb
  let w ← parseFraction sw
  let budget ← match rest with
    | [] => some (n+1)
    | [x] => x.toNat?
    | _ => none
  guard (0 < n && 0 < b)
  let result := match (if dyadic then dyadicSolve else solve) n t b w budget with
    | none => "none"
    | some l => String.intercalate " " (l.map toString)
  if extra then
    let o := (if dyadic then dyadicOracle else oracle) t b w
    let positions := List.range (n+1)
    let ends := positions.map fun p => if (checkEnd o n p).1 then "1" else "0"
    let edges := positions.flatMap fun q =>
      (List.range q).map fun p => if (checkEdge o n p q).1 then "1" else "0"
    return result ++ "\t" ++ String.join ends ++ "\t" ++ String.join edges
  else return result

def batch (dyadic extra : Bool) : IO UInt32 := do
  let stream ← IO.getStdin
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let args := (line.trimAscii.toString.splitOn " ").filter (· != "")
    let some result := answer dyadic extra args | do
      IO.eprintln "Expected positive n, exponent 1 or 2, positive b, nonnegative w and optional budget"
      return 2
    IO.println result
  return 0

end StructureCompetition.CubicArithmetic

def main (args : List String) : IO UInt32 := do
  let (dyadic,args) := match args with
    | "--dyadic" :: rest => (true,rest)
    | _ => (false,args)
  if args == ["--batch"] then return ← batch dyadic false
  if args == ["--audit"] then return ← batch dyadic true
  let some result := answer dyadic false args | do
    IO.eprintln "Usage: [--dyadic] n {1|2} b w [budget]. Use nonnegative integers or fractions a/b."
    return 2
  IO.println result
  return 0
