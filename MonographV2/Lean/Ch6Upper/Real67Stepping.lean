module

public import Ch6Upper.Real67Core

/-! Gate-by-gate stepping lemmas for `runForward174` and `forwardTape224` so large 7-product
records reduce in O(1) depth per `decide +kernel` step with < 150 MB RAM. -/

@[expose] public section

namespace Ch6Upper.Real67

deriving instance DecidableEq for Jet174
deriving instance DecidableEq for TapeEntry


def stepGate174 (ab : Nat × Nat) (W : List (Nat × List Jet174)) (rem : List Jet174) :
    Option (List (Nat × List Jet174) × List Jet174) :=
  let (a, b) := ab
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
          some (W ++ [(a + b, red)], rem2)
    | _, _ => none

theorem runForward174_loop_cons (ab : Nat × Nat) (gs : List (Nat × Nat))
    (W : List (Nat × List Jet174)) (rem : List Jet174)
    {W' : List (Nat × List Jet174)} {rem' : List Jet174}
    (h : stepGate174 ab W rem = some (W', rem')) :
    runForward174.loop (ab :: gs) W rem = runForward174.loop gs W' rem' := by
  obtain ⟨a, b⟩ := ab
  unfold stepGate174 at h
  dsimp at h
  conv => lhs; unfold runForward174.loop
  by_cases hle : a + b ≤ maxPivotDeg W
  · simp [hle] at h
  · simp only [hle, ↓reduceIte] at h ⊢
    cases ha : lookupBasis174 W a <;> cases hb : lookupBasis174 W b <;> simp [ha, hb] at h ⊢
    case some.some Wa Wb =>
      cases hF : buildLin174 a W Wa rem <;> simp [hF] at h ⊢
      case some pF =>
        obtain ⟨F, rem1⟩ := pF
        cases hG : buildLin174 b W Wb rem1 <;> simp [hG] at h ⊢
        case some pG =>
          obtain ⟨G, rem2⟩ := pG
          rcases h with ⟨rfl, rfl⟩
          rfl

def stepGate224 (ab : Nat × Nat) (W : List (Nat × List B224)) (pos : Nat)
    (remX : List B224) (tapeRev : List TapeEntry) :
    Option (List (Nat × List B224) × Nat × List B224 × List TapeEntry) :=
  let (a, b) := ab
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
          some (W ++ [(r, wClean)], pos2, remX2, entry :: tapeRev)
  | _, _ => none

theorem forwardTape224_loop_cons (ab : Nat × Nat) (gs : List (Nat × Nat))
    (W : List (Nat × List B224)) (pos : Nat) (remX : List B224) (tapeRev : List TapeEntry)
    {W' : List (Nat × List B224)} {pos' : Nat} {remX' : List B224} {tapeRev' : List TapeEntry}
    (h : stepGate224 ab W pos remX tapeRev = some (W', pos', remX', tapeRev')) :
    forwardTape224.loop (ab :: gs) W pos remX tapeRev =
      forwardTape224.loop gs W' pos' remX' tapeRev' := by
  obtain ⟨a, b⟩ := ab
  unfold stepGate224 at h
  dsimp at h
  conv => lhs; unfold forwardTape224.loop
  cases ha : lookupBallBasis W a <;> cases hb : lookupBallBasis W b <;> simp [ha, hb] at h ⊢
  case some.some Wa Wb =>
    cases hf : buildOperand224 a W (padBalls (a + 1) Wa) pos remX [(a, none)] <;> simp [hf] at h ⊢
    case some pf =>
      obtain ⟨f, fl, pos1, remX1⟩ := pf
      cases hg : buildOperand224 b W (padBalls (b + 1) Wb) pos1 remX1 [(b, none)] <;> simp [hg] at h ⊢
      case some pg =>
        obtain ⟨g, gl, pos2, remX2⟩ := pg
        cases hz : zeroPivotRows224 W (subtractOld224 (padBalls (a + b + 1) (pbMul f g)) W (padBalls (a + b + 1) (pbMul f g))) <;>
          simp [hz] at h ⊢
        case some wClean =>
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          rfl

def runSteps174 : List (Nat × Nat) → List (Nat × List Jet174) → List Jet174 →
    Option (List (Nat × List Jet174) × List Jet174)
  | [], W, rem => some (W, rem)
  | g :: gs, W, rem =>
    match stepGate174 g W rem with
    | none => none
    | some (W', rem') => runSteps174 gs W' rem'

theorem runForward174_loop_append (pre suf : List (Nat × Nat))
    (W : List (Nat × List Jet174)) (rem : List Jet174)
    {W' : List (Nat × List Jet174)} {rem' : List Jet174}
    (h : runSteps174 pre W rem = some (W', rem')) :
    runForward174.loop (pre ++ suf) W rem = runForward174.loop suf W' rem' := by
  induction pre generalizing W rem with
  | nil =>
    simp [runSteps174] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | cons g gs ih =>
    unfold runSteps174 at h
    cases hs : stepGate174 g W rem with
    | none => simp [hs] at h
    | some p =>
      obtain ⟨W1, rem1⟩ := p
      simp [hs] at h
      rw [List.cons_append, runForward174_loop_cons g (gs ++ suf) W rem hs]
      exact ih W1 rem1 h

def runSteps224 : List (Nat × Nat) → List (Nat × List B224) → Nat → List B224 → List TapeEntry →
    Option (List (Nat × List B224) × Nat × List B224 × List TapeEntry)
  | [], W, pos, remX, tapeRev => some (W, pos, remX, tapeRev)
  | g :: gs, W, pos, remX, tapeRev =>
    match stepGate224 g W pos remX tapeRev with
    | none => none
    | some (W', pos', remX', tapeRev') => runSteps224 gs W' pos' remX' tapeRev'

theorem forwardTape224_loop_append (pre suf : List (Nat × Nat))
    (W : List (Nat × List B224)) (pos : Nat) (remX : List B224) (tapeRev : List TapeEntry)
    {W' : List (Nat × List B224)} {pos' : Nat} {remX' : List B224} {tapeRev' : List TapeEntry}
    (h : runSteps224 pre W pos remX tapeRev = some (W', pos', remX', tapeRev')) :
    forwardTape224.loop (pre ++ suf) W pos remX tapeRev =
      forwardTape224.loop suf W' pos' remX' tapeRev' := by
  induction pre generalizing W pos remX tapeRev with
  | nil =>
    simp [runSteps224] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    rfl
  | cons g gs ih =>
    unfold runSteps224 at h
    cases hs : stepGate224 g W pos remX tapeRev with
    | none => simp [hs] at h
    | some p =>
      obtain ⟨W1, pos1, rem1, t1⟩ := p
      simp [hs] at h
      rw [List.cons_append, forwardTape224_loop_cons g (gs ++ suf) W pos remX tapeRev hs]
      exact ih W1 pos1 rem1 t1 h

end Ch6Upper.Real67
