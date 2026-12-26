module

public import Ch6Upper.Real67Core

/-! Row-chunked reduction helper for `certifyAdjoint80` keeping peak kernel WHNF memory `< 750 MB`
without unpacking `TapeEntry` DAGs into flat AST literals. -/

@[expose] public section

namespace Ch6Upper.Real67

def adjScale96 : Int := (2 : Int) ^ 96

def adjXCtr (rec : Record67) : List B224 :=
  rec.weights.map (fun w => ⟨w * adjScale96, 0⟩)

def adjXBox (rec : Record67) : List B224 :=
  certifyAdjoint80.buildBox rec adjScale96 rec.weights 0

def adjChunk (rec : Record67) (rows : List Nat) : Option (List (B224 × List B224)) :=
  match forwardTape224 rec.word (adjXCtr rec), forwardTape224 rec.word (adjXBox rec) with
  | some (WCtr, _), some (WBox, tapeRev) =>
    let topP := getAssocBalls WCtr rec.r
    let xBoxArr := (adjXBox rec).toArray
    let numParams := rec.weights.length
    some (rows.map fun outRow =>
      (getBallAt topP outRow,
       selectActiveBalls rec.active (adjointRow224 WBox tapeRev xBoxArr numParams rec.r outRow)))
  | _, _ => none

def adjNonpivots (rec : Record67) : Option (List Nat) :=
  match forwardTape224 rec.word (adjXBox rec) with
  | some (WBox, _) =>
    some ((List.range rec.r).filter (fun i => 1 ≤ i && !(memPivots i WBox)))
  | none => none

theorem adjChunk_append (rec : Record67) (r1 r2 : List Nat)
    {fj1 fj2 : List (B224 × List B224)}
    (h1 : adjChunk rec r1 = some fj1) (h2 : adjChunk rec r2 = some fj2) :
    adjChunk rec (r1 ++ r2) = some (fj1 ++ fj2) := by
  unfold adjChunk at h1 h2 ⊢
  cases hc : forwardTape224 rec.word (adjXCtr rec) with
  | none => rw [hc] at h1; dsimp only at h1; cases h1
  | some pc =>
    obtain ⟨WCtr, tCtr⟩ := pc
    cases hb : forwardTape224 rec.word (adjXBox rec) with
    | none => rw [hc, hb] at h1; dsimp only at h1; cases h1
    | some pb =>
      obtain ⟨WBox, tapeRev⟩ := pb
      rw [hc, hb] at h1 h2
      dsimp only at h1 h2 ⊢
      injection h1 with e1
      injection h2 with e2
      rw [← e1, ← e2, List.map_append]

def finishAdjointFromFJ (rec : Record67) (fj : List (B224 × List B224)) : Bool :=
  let n := rec.active.length
  let bCols := transposeInt n rec.precond174
  let zeroVec := List.replicate n b224Zero
  let zeroMat := List.replicate n zeroVec
  match accumPrecond224 n bCols fj zeroVec zeroMat with
  | none => false
  | some (steps, prods) => checkStepAndDefect224 0 steps prods

theorem certifyAdjoint80_of_chunks (rec : Record67) (np : List Nat)
    (fj : List (B224 × List B224))
    (hnp : adjNonpivots rec = some np)
    (hlen : (np.length != rec.active.length) = false)
    (hfj : adjChunk rec np = some fj)
    (hfin : finishAdjointFromFJ rec fj = true) :
    certifyAdjoint80 rec = true := by
  unfold adjNonpivots at hnp
  unfold adjChunk at hfj
  unfold certifyAdjoint80
  change (match forwardTape224 rec.word (adjXCtr rec), forwardTape224 rec.word (adjXBox rec) with
    | some (WCtr, _), some (WBox, tapeRev) => _
    | _, _ => false) = true
  cases hc : forwardTape224 rec.word (adjXCtr rec) with
  | none => rw [hc] at hfj; dsimp only at hfj; cases hfj
  | some pc =>
    obtain ⟨WCtr, tCtr⟩ := pc
    cases hb : forwardTape224 rec.word (adjXBox rec) with
    | none => rw [hb] at hnp; dsimp only at hnp; cases hnp
    | some pb =>
      obtain ⟨WBox, tapeRev⟩ := pb
      rw [hb] at hnp
      rw [hc, hb] at hfj
      dsimp only at hnp hfj ⊢
      injection hnp with enp
      rw [enp, hlen]
      simp only [Bool.false_eq_true, ↓reduceIte]
      change (match accumPrecond224 rec.active.length (transposeInt rec.active.length rec.precond174)
          (List.map (fun outRow =>
            (getBallAt (getAssocBalls WCtr rec.r) outRow,
             selectActiveBalls rec.active (adjointRow224 WBox tapeRev (adjXBox rec).toArray rec.weights.length rec.r outRow))) np)
          (List.replicate rec.active.length b224Zero)
          (List.replicate rec.active.length (List.replicate rec.active.length b224Zero)) with
        | none => false
        | some (steps, prods) => checkStepAndDefect224 0 steps prods) = true
      injection hfj with efj
      rw [efj]
      exact hfin

end Ch6Upper.Real67
