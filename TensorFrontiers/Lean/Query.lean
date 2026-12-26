import TensorFrontiers.TR19.Answer

/-! A small driver for the practical branches of the exact solver.

    lake env lean --run Query.lean 5 5 5

The all-formats fallback enumerates extremely large coefficient boxes.
This driver detects that branch without attempting to allocate them.
-/

open TensorFrontiers.TR19

def showFormat (ns : List Nat) : IO Unit := do
  if ns.length < 3 || ns.any (· < 2) || ns.mergeSort != ns then
    throw (IO.userError "Use at least three nondecreasing dimensions, each at least two.")
  let n : Fin ns.length → ℕ := fun i => ns.get i
  match Effective.dispatch ns.length n with
  | none =>
    IO.println s!"{ns}  general certificate branch (enumeration skipped)"
  | some m =>
    let result := solve n
    let expected := Effective.linear m
    if result.coefficients != expected.coefficients ||
        result.lower != expected.lower || result.upper != expected.upper then
      throw (IO.userError "unexpected linear output")
    IO.println s!"{ns}  tau = 1/sqrt({m})  coefficients {result.coefficients}  interval [{result.lower}, {result.upper}]"

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    for ns in [[5,5,5], [6,6,6], [4,102,102], [4,1000000000002,1000000000002],
        [8,14,14], [8,15,15], [7,7,7,7], [2,5,5,6], [2,3,4,5,120],
        [2,3,7,7,7], [6,6,6,6], [4,5,5,5],
        [2,3,5,7], [3,3,5,6], [3,3,5,7], [3,3,6,6], [3,3,6,7], [5,5,6,7],
        [5,5,5,5]] do
      showFormat ns
  else if args == ["--small"] then
    for a in [2:9] do
      for b in [a:9] do
        for c in [b:9] do
          showFormat [a,b,c]
          for d in [c:9] do
            showFormat [a,b,c,d]
  else
    let some ns := args.mapM String.toNat?
      | throw (IO.userError "Each dimension must be a natural number.")
    showFormat ns
