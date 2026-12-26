import SixTau00InputData
import DyadicJetBounds
namespace ChapterSixVolume

def sixTau00OutputJet (s:GraphState) (i:Nat):Option FrozenDyadicJet := do
  let init := (FValue.scalar ⟨0,0⟩).toJet 38 sixTauK
  let z ← (List.range 12).foldlM (fun z j => do
    let e ← sixTauEnds[j]?
    let v ← s.lookup e
    let b := DyadicIvl.ofFrac sixTau00S ((sixTau00Braw.getD i #[]).getD j 0) sixTau00Bden
    pure (z.add ((v.toJet 38 sixTauK).scale sixTau00S b 38 sixTauK) 38 sixTauK)) init
  let rad ← sixTau00Radius[i]?
  let ri := sixTau00OfPair rad
  let a := z.a.set! (26+i) ((z.a.getD (26+i) ⟨0,0⟩).add ri.neg)
  pure {z with a := a}

def sixTau00OutputOK (s:GraphState) (i:Nat):Bool :=
  match sixTau00OutputJet s i, sixTau00Radius[i]? with
  | some z,some r => decide ((z.thaw 38 sixTauK).totalBound*r.2 < sixTau00S*r.1)
  | _,_ => false

def sixTau00Check : Bool :=
  match sixTau00Run with
  | some s => s.fresh==sixTauK && (List.range 12).all (sixTau00OutputOK s)
  | none=>false
end ChapterSixVolume
