module

public import LogRank.MotionAverage
public import LogRank.PeriodPolynomial

/-! The costs for hidden choices are polynomial in the three bit parameters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}


variable {a v w : ℕ → ℕ}

theorem grows_stages (ha : Grows a) (hv : Grows v) :
    Grows (fun x => stagesCost (a x) (v x)) := by
  have hc := hv.add (fixed 1)
  have hp : Grows (fun x => power (v x+1)) := ((fixed 6).add hc).add hc
  have ht : Grows (fun x => tests (a x) (v x)) := ((fixed 32).mul ha).mul hp
  have hs : Grows (fun x => steps (a x) (v x)) := ((fixed 16).mul ha).mul (ht.add (fixed 2))
  have hm : Grows (fun x => cap (a x) (v x)) := ((hs.add ht).add (fixed 3)).add (ha.mul hp)
  have hl := (fixed 2).mul (((fixed 12).add hm).add hm)
  have hi : Grows (fun x => indexBound (cap (a x) (v x))) :=
    (fixed 2).mul ((fixed 1).add (hm.mul (((fixed 8192).mul (hl.pow 2)).pow 2)))
  have hj := ((((fixed 2).mul hl).add hm).add (fixed 1)).mul hi
  have he : Grows (fun x => expense (cap (a x) (v x))) :=
    (hm.add hj).add ((fixed 2).mul hi)
  exact (hs.mul he).add (((fixed 2).mul hm).add (fixed 1))

theorem grows_charge (ha : Grows a) (hv : Grows v) :
    Grows (fun x => charge (a x) (v x)) :=
  (ha.mul (((grows_stages (ha.add (fixed 1)) hv).add
    ((hv.add hv).add (fixed 1))).add ha)).add (fixed 3)

theorem grows_private (ha : Grows a) (hv : Grows v) :
    Grows (fun x => privateBits (a x) (v x)) :=
  grows_charge (((fixed 2).mul ha).add (fixed 2)) hv

theorem grows_price (ha : Grows a) (hw : Grows w) (hv : Grows v) :
    Grows (fun x => priceOn (a x) (w x) (v x)) := by
  have hs := hv.add ((hw.add (fixed 1)).mul (hv.add hv))
  exact ((fixed 2).mul hw).add (hv.add (grows_private ha (hs.add hs)))

end LogRank.Motion
