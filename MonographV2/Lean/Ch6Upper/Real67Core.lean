module

public import Ch6Upper.Real67Data

/-!
# Literal Numerical Certificate Verifiers for All 19 Records of `REAL-SPECTRA-67`

Verifies **both** independent numerical certificates from `REAL-SPECTRA-67.md` §§2–3
across all **19** records `(5, 15..17)`, `(6, 21..28)`, `(7, 33..40)` in `real67.json`
via pure-integer `decide +kernel`:
1. **Forward `2^-174 ℤ` Interval Verifier (`real67.py`)**:
   Outward-rounded endpoints on `2^-174 ℤ`, box radius `δ = 2^-72` (`RADIUS = 2^102`),
   verifying `‖B f(z_0)‖_∞ < δ / 4` (`4 * step < 2^102`) and
   `sup_{‖z - z_0‖_∞ ≤ δ} ‖I - B Df(z)‖_∞ < 1/4` (`4 * gap < 2^174`).
2. **Reverse/Adjoint `2^-80` Ball Verifier (`real67_adjoint.py`)**:
   224-bit midpoint-radius ball arithmetic (`U = 2^224`, box radius `2^-80 = 2^144 / 2^224`),
   running the exact backward adjoint tape of `W_{a+b} = P - ∑_{j ∈ old} P_j W_j`
   and verifying pivot containment `0 ∈ w[d]`, `‖B f(z_0)‖_∞ < 2^-80 / 4`, and
   `sup_{‖z - z_0‖_∞ ≤ 2^-80} ‖I - B Df_adj(z)‖_∞ < 1/4`.
-/

@[expose] public section

namespace Ch6Upper.Real67

/-! ### 1. `2^-174 ℤ` Outward-Rounded Dyadic Intervals (`real67.py`) -/

def S174 : Int := (2 : Int) ^ 174
def RAD102 : Int := (2 : Int) ^ 102

structure I174 where
  lo : Int
  hi : Int
  deriving DecidableEq

def iZero : I174 := ⟨0, 0⟩
def iOne : I174 := ⟨S174, S174⟩
def iPoint (c : Int) : I174 := ⟨c, c⟩
def iPlus (a b : I174) : I174 := ⟨a.lo + b.lo, a.hi + b.hi⟩
def iNeg (a : I174) : I174 := ⟨-a.hi, -a.lo⟩
def iSub (a b : I174) : I174 := ⟨a.lo - b.hi, a.hi - b.lo⟩
def iMag (a : I174) : Int := max (a.lo.natAbs : Int) (a.hi.natAbs : Int)

def iMul (a b : I174) : I174 :=
  if a == iZero || b == iZero then iZero
  else if a == iOne then b
  else if b == iOne then a
  else
    let p1 := a.lo * b.lo
    let p2 := a.lo * b.hi
    let p3 := a.hi * b.lo
    let p4 := a.hi * b.hi
    let mn := min (min p1 p2) (min p3 p4)
    let mx := max (max p1 p2) (max p3 p4)
    ⟨mn / S174, -((-mx) / S174)⟩

/-! ### 2. Single-Pass Forward Vector-Jet Reduced-Register Evaluator (`real67.py`) -/

structure Jet174 where
  cVal : I174
  bVal : I174
  bGrad : List I174

def j174Zero : Jet174 := ⟨iZero, iZero, []⟩
def j174One : Jet174 := ⟨iOne, iOne, []⟩

def g174Add : List I174 → List I174 → List I174
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => iPlus x y :: g174Add xs ys

def g174Neg (g : List I174) : List I174 := g.map iNeg

def g174Scale (c : I174) (g : List I174) : List I174 :=
  if c == iZero then []
  else if c == iOne then g
  else g.map (iMul c)

def j174Add (a b : Jet174) : Jet174 :=
  ⟨iPlus a.cVal b.cVal, iPlus a.bVal b.bVal, g174Add a.bGrad b.bGrad⟩

def j174Neg (a : Jet174) : Jet174 :=
  ⟨iNeg a.cVal, iNeg a.bVal, g174Neg a.bGrad⟩

def j174Mul (a b : Jet174) : Jet174 :=
  ⟨iMul a.cVal b.cVal, iMul a.bVal b.bVal,
   g174Add (g174Scale b.bVal a.bGrad) (g174Scale a.bVal b.bGrad)⟩

def p174Add : List Jet174 → List Jet174 → List Jet174
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => j174Add x y :: p174Add xs ys

def p174Scale (c : Jet174) (p : List Jet174) : List Jet174 :=
  p.map (j174Mul c)

def p174Mul : List Jet174 → List Jet174 → List Jet174
  | [], _ => []
  | x :: xs, ys => p174Add (p174Scale x ys) (j174Zero :: p174Mul xs ys)

def unitGrad174 : Nat → List I174
  | 0 => [iOne]
  | k + 1 => iZero :: unitGrad174 k

def findActiveIdx : List Nat → Nat → Nat → Option Nat
  | [], _, _ => none
  | a :: as, target, idx =>
    if a == target then some idx else findActiveIdx as target (idx + 1)

def makeParamJets174 (weights : List Int) (active : List Nat) : List Jet174 :=
  let scale46 : Int := (2 : Int) ^ 46
  let rec go : List Int → Nat → List Jet174
    | [], _ => []
    | w :: ws, pos =>
      let c := w * scale46
      let cI := iPoint c
      let j := match findActiveIdx active pos 0 with
        | none => ⟨cI, cI, []⟩
        | some idx => ⟨cI, ⟨c - RAD102, c + RAD102⟩, unitGrad174 idx⟩
      j :: go ws (pos + 1)
  go weights 0

def lookupBasis174 : List (Nat × List Jet174) → Nat → Option (List Jet174)
  | [], _ => none
  | (d, p) :: rest, target => if d == target then some p else lookupBasis174 rest target

def buildLin174 (head : Nat) :
    List (Nat × List Jet174) → List Jet174 → List Jet174 → Option (List Jet174 × List Jet174)
  | [], acc, remParams => some (acc, remParams)
  | (d, h0) :: rest, acc, remParams =>
    if d < head then
      match remParams with
      | [] => none
      | p :: ps => buildLin174 head rest (p174Add acc (p174Scale p h0)) ps
    else
      buildLin174 head rest acc remParams

def extractAndZeroAt174 : List Jet174 → Nat → (Jet174 × List Jet174)
  | [], _ => (j174Zero, [])
  | x :: xs, 0 => (x, j174Zero :: xs)
  | x :: xs, k + 1 =>
    match extractAndZeroAt174 xs k with
    | (pd, xs') => (pd, x :: xs')

def reducePivots174 (p : List Jet174) : List (Nat × List Jet174) → List Jet174
  | [] => p
  | (d, wd) :: rest =>
    match extractAndZeroAt174 p d with
    | (pd, pZeroed) =>
      let sc := j174Neg pd
      let p' := p174Add pZeroed (p174Scale sc (wd.take d))
      reducePivots174 p' rest

def maxPivotDeg {α : Type} : List (Nat × α) → Nat
  | [] => 0
  | (d, _) :: rest => max d (maxPivotDeg rest)

def memPivots {α : Type} : Nat → List (Nat × α) → Bool
  | _, [] => false
  | k, (d, _) :: rest => (k == d) || memPivots k rest

def runForward174 (word : List (Nat × Nat)) (params : List Jet174) :
    Option (List (Nat × List Jet174) × List Jet174) :=
  let init : List (Nat × List Jet174) := [(1, [j174Zero, j174One])]
  let rec loop : List (Nat × Nat) → List (Nat × List Jet174) → List Jet174 →
      Option (List (Nat × List Jet174) × List Jet174)
    | [], W, rem =>
      if rem.isEmpty then
        match W.getLast? with
        | none => none
        | some (_, topP) => some (W, topP)
      else none
    | (a, b) :: gs, W, rem =>
      if a + b ≤ maxPivotDeg W then none
      else
        match lookupBasis174 W a, lookupBasis174 W b with
        | some Wa, some Wb =>
          match buildLin174 a W Wa rem with
          | none => none
          | some (F, rem1) =>
            match buildLin174 b W Wb rem1 with
            | none => none
            | some (G, rem2) =>
              let raw := p174Mul F G
              let red := reducePivots174 raw W.reverse
              loop gs (W ++ [(a + b, red)]) rem2
        | _, _ => none
  loop word init params

def padGrad174 : Nat → List I174 → List I174
  | 0, _ => []
  | n + 1, [] => iZero :: padGrad174 n []
  | n + 1, x :: xs => x :: padGrad174 n xs

def extractNonpivotJets174 (r n : Nat) (W : List (Nat × List Jet174)) (topP : List Jet174) :
    List (I174 × List I174) :=
  let rec go : Nat → List Jet174 → List (I174 × List I174)
    | _, [] => []
    | idx, j :: js =>
      let tail := go (idx + 1) js
      if 1 ≤ idx && idx < r && !(memPivots idx W) then
        (j.cVal, padGrad174 n j.bGrad) :: tail
      else
        tail
  go 0 topP

/-- Transpose an `n × n` integer matrix via single-pass peel without `getD`. -/
def peelHeadsInt : List (List Int) → Option (List Int × List (List Int))
  | [] => some ([], [])
  | [] :: _ => none
  | (h :: t) :: rest =>
    match peelHeadsInt rest with
    | none => none
    | some (hs, ts) => some (h :: hs, t :: ts)

def transposeInt : Nat → List (List Int) → List (List Int)
  | 0, _ => []
  | k + 1, rows =>
    match peelHeadsInt rows with
    | none => []
    | some (col, rest) => col :: transposeInt k rest

/-- Single-pass outer-product accumulation computing `(B * f(z_0), B * Df(z))` while evaluating
each row of `(f, Df)` **strictly once**. -/
def accumPrecond174 (n : Nat) :
    List (List Int) → List (I174 × List I174) → List I174 → List (List I174) →
      Option (List I174 × List (List I174))
  | [], [], stepAcc, prodAcc => some (stepAcc, prodAcc)
  | bCol :: bCols, (fRow, jRow) :: fjRows, stepAcc, prodAcc =>
    if jRow.length == n && bCol.length == n then
      let stepAcc' := stepAcc.zipWith (fun acc bij => iPlus acc (iMul (iPoint bij) fRow)) bCol
      let prodAcc' := prodAcc.zipWith
        (fun accRow bij =>
          let bI := iPoint bij
          accRow.zipWith (fun acc a => iPlus acc (iMul bI a)) jRow)
        bCol
      accumPrecond174 n bCols fjRows stepAcc' prodAcc'
    else none
  | _, _, _, _ => none

def checkStepAndDefect174 : Nat → List I174 → List (List I174) → Bool
  | _, [], [] => true
  | rowIdx, s :: ss, pRow :: pRows =>
    let stepOk : Bool := decide (4 * iMag s < RAD102)
    let rec rowGap : Nat → List I174 → Int → Int
      | _, [], acc => acc
      | colIdx, entry :: es, acc =>
        let target := if rowIdx == colIdx then iOne else iZero
        let err := iSub target entry
        rowGap (colIdx + 1) es (acc + iMag err)
    let gap := rowGap 0 pRow 0
    stepOk && decide (4 * gap < S174) && checkStepAndDefect174 (rowIdx + 1) ss pRows
  | _, _, _ => false

def hasNoDupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && hasNoDupNat xs

def certifyForward174 (rec : Record67) : Bool :=
  let n := rec.active.length
  let metaOk : Bool :=
    rec.word.length == rec.m &&
    n + rec.m + 1 == rec.r &&
    hasNoDupNat rec.active &&
    rec.active.all (fun j => j < rec.weights.length) &&
    rec.precond174.length == n &&
    rec.precond174.all (fun row => row.length == n)
  if !metaOk then false
  else
    let params := makeParamJets174 rec.weights rec.active
    match runForward174 rec.word params with
    | none => false
    | some (W, topP) =>
      match W.getLast? with
      | none => false
      | some (topDeg, _) =>
        if topDeg != rec.r then false
        else
          let fj := extractNonpivotJets174 rec.r n W topP
          if fj.length != n then false
          else
            let bCols := transposeInt n rec.precond174
            let zeroVec := List.replicate n iZero
            let zeroMat := List.replicate n zeroVec
            match accumPrecond174 n bCols fj zeroVec zeroMat with
            | none => false
            | some (steps, prods) => checkStepAndDefect174 0 steps prods

/-! ### 3. Reverse/Adjoint `2^-80` 224-Bit Ball Verifier (`real67_adjoint.py`) -/

def U224 : Int := (2 : Int) ^ 224
def RAD80_224 : Int := (2 : Int) ^ 144

structure B224 where
  c : Int
  r : Int
  deriving DecidableEq

def b224Zero : B224 := ⟨0, 0⟩
def b224One : B224 := ⟨U224, 0⟩
def b224Add (a b : B224) : B224 := ⟨a.c + b.c, a.r + b.r⟩
def b224Sub (a b : B224) : B224 := ⟨a.c - b.c, a.r + b.r⟩
def b224Abs (a : B224) : Int := (a.c.natAbs : Int) + a.r
def b224ContainsZero (a : B224) : Bool := decide ((a.c.natAbs : Int) ≤ a.r)

def b224Mul (a b : B224) : B224 :=
  if a == b224Zero || b == b224Zero then b224Zero
  else if a == b224One then b
  else if b == b224One then a
  else
    let p := a.c * b.c
    let q := p / U224
    let e := p % U224
    let r := (e + (a.c.natAbs : Int) * b.r + (b.c.natAbs : Int) * a.r + a.r * b.r + U224 - 1) / U224
    ⟨q, r⟩

def pbAdd : List B224 → List B224 → List B224
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => b224Add x y :: pbAdd xs ys

def pbSub : List B224 → List B224 → List B224
  | [], b => b.map (fun y => ⟨-y.c, y.r⟩)
  | a, [] => a
  | x :: xs, y :: ys => b224Sub x y :: pbSub xs ys

def pbScale (c : B224) (p : List B224) : List B224 :=
  if c == b224Zero then p.map (fun _ => b224Zero)
  else p.map (b224Mul c)

def pbMul : List B224 → List B224 → List B224
  | [], _ => []
  | x :: xs, ys => pbAdd (pbScale x ys) (b224Zero :: pbMul xs ys)

def padBalls : Nat → List B224 → List B224
  | 0, _ => []
  | k + 1, [] => b224Zero :: padBalls k []
  | k + 1, x :: xs => x :: padBalls k xs

def getBallAt : List B224 → Nat → B224
  | [], _ => b224Zero
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getBallAt xs k

def setBallAt : List B224 → Nat → B224 → List B224
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, k + 1, v => x :: setBallAt xs k v

def pbDotPos : List B224 → List B224 → B224
  | _ :: xs, _ :: ys =>
    let rec go : List B224 → List B224 → B224 → B224
      | [], _, acc => acc
      | _, [], acc => acc
      | a :: as, b :: bs, acc => go as bs (b224Add acc (b224Mul a b))
    go xs ys b224Zero
  | _, _ => b224Zero

structure TapeEntry where
  r : Nat
  old : List (Nat × List B224)
  f : List B224
  fl : List (Nat × Option Nat)
  g : List B224
  gl : List (Nat × Option Nat)
  raw : List B224

def lookupBallBasis : List (Nat × List B224) → Nat → Option (List B224)
  | [], _ => none
  | (d, p) :: rest, target => if d == target then some p else lookupBallBasis rest target

def buildOperand224 (h : Nat) :
    List (Nat × List B224) → List B224 → Nat → List B224 → List (Nat × Option Nat) →
      Option (List B224 × List (Nat × Option Nat) × Nat × List B224)
  | [], acc, pos, remX, termsRev => some (acc, termsRev.reverse, pos, remX)
  | (u, basis) :: rest, acc, pos, remX, termsRev =>
    if u < h then
      match remX with
      | [] => none
      | xk :: xs =>
        buildOperand224 h rest (pbAdd acc (pbScale xk basis)) (pos + 1) xs ((u, some pos) :: termsRev)
    else
      buildOperand224 h rest acc pos remX termsRev

def subtractOld224 (raw : List B224) : List (Nat × List B224) → List B224 → List B224
  | [], w => w
  | (d, wd) :: rest, w =>
    let rd := getBallAt raw d
    subtractOld224 raw rest (pbSub w (pbScale rd wd))

def zeroPivotRows224 : List (Nat × List B224) → List B224 → Option (List B224)
  | [], w => some w
  | (d, _) :: rest, w =>
    if b224ContainsZero (getBallAt w d) then
      zeroPivotRows224 rest (setBallAt w d b224Zero)
    else none

def forwardTape224 (word : List (Nat × Nat)) (xBalls : List B224) :
    Option (List (Nat × List B224) × List TapeEntry) :=
  let init : List (Nat × List B224) := [(1, [b224Zero, b224One])]
  let rec loop : List (Nat × Nat) → List (Nat × List B224) → Nat → List B224 → List TapeEntry →
      Option (List (Nat × List B224) × List TapeEntry)
    | [], W, _, remX, tapeRev =>
      if remX.isEmpty then some (W, tapeRev) else none
    | (a, b) :: gs, W, pos, remX, tapeRev =>
      let r := a + b
      match lookupBallBasis W a, lookupBallBasis W b with
      | some Wa, some Wb =>
        match buildOperand224 a W (padBalls (a + 1) Wa) pos remX [(a, none)] with
        | none => none
        | some (f, fl, pos1, remX1) =>
          match buildOperand224 b W (padBalls (b + 1) Wb) pos1 remX1 [(b, none)] with
          | none => none
          | some (g, gl, pos2, remX2) =>
            let raw := padBalls (r + 1) (pbMul f g)
            let w1 := subtractOld224 raw W raw
            match zeroPivotRows224 W w1 with
            | none => none
            | some wClean =>
              let entry : TapeEntry := ⟨r, W, f, fl, g, gl, raw⟩
              loop gs (W ++ [(r, wClean)]) pos2 remX2 (entry :: tapeRev)
      | _, _ => none
  loop word init 0 xBalls []

def updateAssocBalls (uMap : List (Nat × List B224)) (d : Nat) (fn : List B224 → List B224) :
    List (Nat × List B224) :=
  uMap.map fun (k, v) => if k == d then (k, fn v) else (k, v)

def getAssocBalls (uMap : List (Nat × List B224)) (d : Nat) : List B224 :=
  (lookupBallBasis uMap d).getD []

def setListAt {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, k + 1, v => x :: setListAt xs k v

def sliceTerm224 (h : List B224) (r d : Nat) : List B224 :=
  (List.range (d + 1)).map fun i => getBallAt h (r - i)

def backwardStepOld (w raw : List B224) :
    List (Nat × List B224) → List B224 → List (Nat × List B224) → (List B224 × List (Nat × List B224))
  | [], t, uMap => (t, uMap)
  | (d, Wd) :: rest, t, uMap =>
    let td := b224Sub (getBallAt w d) (pbDotPos w Wd)
    let t' := setBallAt t d td
    let rd := getBallAt raw d
    let wTrunc := padBalls (d + 1) w
    let uMap' := updateAssocBalls uMap d (fun ud => pbSub ud (pbScale rd wTrunc))
    backwardStepOld w raw rest t' uMap'

def backwardLine224 (r : Nat) (h : List B224) (W : List (Nat × List B224)) (xArr : Array B224) :
    List (Nat × Option Nat) → List (Nat × List B224) → List B224 →
      (List (Nat × List B224) × List B224)
  | [], uMap, grad => (uMap, grad)
  | (d, optK) :: rest, uMap, grad =>
    let term := sliceTerm224 h r d
    match optK with
    | none =>
      let uMap' := updateAssocBalls uMap d (fun ud => pbAdd ud term)
      backwardLine224 r h W xArr rest uMap' grad
    | some k =>
      let Wd := getAssocBalls W d
      let gk := pbDotPos term Wd
      let xk := xArr.getD k b224Zero
      let uMap' := updateAssocBalls uMap d (fun ud => pbAdd ud (pbScale xk term))
      let grad' := setListAt grad k gk
      backwardLine224 r h W xArr rest uMap' grad'

def adjointRow224 (W : List (Nat × List B224)) (tapeRev : List TapeEntry)
    (xArr : Array B224) (numParams top outRow : Nat) : List B224 :=
  let uInit : List (Nat × List B224) :=
    W.map fun (d, _) =>
      let base := List.replicate (d + 1) b224Zero
      if d == top then (d, setBallAt base outRow b224One) else (d, base)
  let gradInit := List.replicate numParams b224Zero
  let rec loop : List TapeEntry → List (Nat × List B224) → List B224 → List B224
    | [], _, grad => grad
    | e :: es, uMap, grad =>
      let w := padBalls (e.r + 1) (getAssocBalls uMap e.r)
      let (t, uMap1) := backwardStepOld w e.raw e.old w uMap
      let flip := (padBalls (e.r + 1) t).reverse
      let h1 := pbMul flip e.g
      let (uMap2, grad1) := backwardLine224 e.r h1 e.old xArr e.fl uMap1 grad
      let h2 := pbMul flip e.f
      let (uMap3, grad2) := backwardLine224 e.r h2 e.old xArr e.gl uMap2 grad1
      loop es uMap3 grad2
  loop tapeRev uInit gradInit

def selectActiveBalls (active : List Nat) (grad : List B224) : List B224 :=
  let gArr := grad.toArray
  active.map fun idx => gArr.getD idx b224Zero

def accumPrecond224 (n : Nat) :
    List (List Int) → List (B224 × List B224) → List B224 → List (List B224) →
      Option (List B224 × List (List B224))
  | [], [], stepAcc, prodAcc => some (stepAcc, prodAcc)
  | bCol :: bCols, (fRow, jRow) :: fjRows, stepAcc, prodAcc =>
    if jRow.length == n && bCol.length == n then
      let scale50 : Int := (2 : Int) ^ 50
      let stepAcc' := stepAcc.zipWith
        (fun acc bij => b224Add acc (b224Mul ⟨bij * scale50, 0⟩ fRow)) bCol
      let prodAcc' := prodAcc.zipWith
        (fun accRow bij =>
          let bB : B224 := ⟨bij * scale50, 0⟩
          accRow.zipWith (fun acc a => b224Add acc (b224Mul bB a)) jRow)
        bCol
      accumPrecond224 n bCols fjRows stepAcc' prodAcc'
    else none
  | _, _, _, _ => none

def checkStepAndDefect224 : Nat → List B224 → List (List B224) → Bool
  | _, [], [] => true
  | rowIdx, s :: ss, pRow :: pRows =>
    let stepOk : Bool := decide (4 * b224Abs s < RAD80_224)
    let rec rowGap : Nat → List B224 → Int → Int
      | _, [], acc => acc
      | colIdx, entry :: es, acc =>
        let target := if rowIdx == colIdx then b224One else b224Zero
        let err := b224Sub target entry
        rowGap (colIdx + 1) es (acc + b224Abs err)
    let gap := rowGap 0 pRow 0
    stepOk && decide (4 * gap < U224) && checkStepAndDefect224 (rowIdx + 1) ss pRows
  | _, _, _ => false

def certifyAdjoint80 (rec : Record67) : Bool :=
  let n := rec.active.length
  let scale96 : Int := (2 : Int) ^ 96
  let xCtr : List B224 := rec.weights.map (fun w => ⟨w * scale96, 0⟩)
  let rec buildBox : List Int → Nat → List B224
    | [], _ => []
    | w :: ws, idx =>
      let r := if rec.active.contains idx then RAD80_224 else 0
      ⟨w * scale96, r⟩ :: buildBox ws (idx + 1)
  let xBox := buildBox rec.weights 0
  match forwardTape224 rec.word xCtr, forwardTape224 rec.word xBox with
  | some (WCtr, _), some (WBox, tapeRev) =>
    let topP := getAssocBalls WCtr rec.r
    let nonpivots := (List.range rec.r).filter (fun i => 1 ≤ i && !(memPivots i WBox))
    if nonpivots.length != n then false
    else
      let xBoxArr := xBox.toArray
      let numParams := rec.weights.length
      let fj : List (B224 × List B224) := nonpivots.map fun outRow =>
        let fVal := getBallAt topP outRow
        let fullGrad := adjointRow224 WBox tapeRev xBoxArr numParams rec.r outRow
        (fVal, selectActiveBalls rec.active fullGrad)
      let bCols := transposeInt n rec.precond174
      let zeroVec := List.replicate n b224Zero
      let zeroMat := List.replicate n zeroVec
      match accumPrecond224 n bCols fj zeroVec zeroMat with
      | none => false
      | some (steps, prods) => checkStepAndDefect224 0 steps prods
  | _, _ => false


end Ch6Upper.Real67
