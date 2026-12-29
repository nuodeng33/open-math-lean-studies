module

public import RankCompetition.NR01.GaleCatalogue

/-!
Eight seven-coordinate catalogues. Their classification and their path tests are separate obligations.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Small

def book7 : ℕ → Roster
  | 0 => ⟨20,13,0x58291448c451c0c86226128701c0d⟩
  | 1 => ⟨26,13,0x542893092431a0c45829118581c07⟩
  | 2 => ⟨38,13,0x70341848a431a0c8582a0a84c1a0b⟩
  | 3 => ⟨41,13,0x7032188984a1c0c44a230e0681a0b⟩
  | 4 => ⟨42,14,0xe0643093092431c0c84c1c0c84c1c07⟩
  | 5 => ⟨44,13,0x703118494492311470340d0642c15⟩
  | 6 => ⟨50,13,0x6832184b0542890c54260d0581607⟩
  | 7 => ⟨53,13,0x6831160a446160a4461c0c84c1c07⟩
  | _ => ⟨0,0,0⟩

def hint7 (s _t : ℕ) : ℕ :=
  match s with
  | 26 => 32
  | 38 => 64
  | 41 => 96
  | 42 => 128
  | 44 => 160
  | 50 => 192
  | 53 => 224
  | _ => 0

end RankCompetition.NR01.Gale.Small
