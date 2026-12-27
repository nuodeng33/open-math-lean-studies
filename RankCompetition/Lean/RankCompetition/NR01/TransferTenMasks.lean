module

public import RankCompetition.NR01.TransferTenRidge
public import RankCompetition.NR01.TransferNineMovesData

/-! A 30-bit word chooses the removed cells of one of the first
139 rows. Their four-element boundary supplies the cutting
facet in the last position. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten
open RankCompetition.NR01.Odd.Slice

open CapGeometry

def maskCell (p : ℕ) (i : Fin 30) : Finset (Fin 9) :=
  univ.filter fun j => ¬ (Nine.tile p i.val).testBit j.val

def maskPart (p w : ℕ) : Collection (Fin 9) :=
  (univ.filter fun i : Fin 30 => w.testBit i.val).image (maskCell p)

def maskRest (p w : ℕ) : Collection (Fin 9) :=
  (univ.filter fun i : Fin 30 => ¬ w.testBit i.val).image (maskCell p)

def maskSets (p w : ℕ) : Collection (Fin 10) :=
  ((maskRest p w).image fun T => T.image Fin.castSucc) ∪
    ((rim (maskPart p w)).image fun T => insert (Fin.last 9) (T.image Fin.castSucc))

end RankCompetition.NR01.Odd.Ten
