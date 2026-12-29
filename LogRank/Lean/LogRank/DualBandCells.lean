module

public import LogRank.AbundantMain

/-! The two accuracy budgets can differ. Killing one more test direction forces the larger threshold on both channels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DualBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure RealMenu StructureCompetition
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

def Avoid (x y : ℝ) := (-1 < x ∧ x < 1) ∨ (-1 < y ∧ y < 1)

set_option maxHeartbeats 1000000 in
theorem mixed {a b c d e f g h : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h)
    (hs : a+b+c+d = 6) (ht : e+f+g+h = 4)
    (h1 : Avoid a e) (h2 : Avoid b (-f)) (h3 : Avoid (-c) g) (h4 : Avoid (-d) (-h))
    (h13 : Avoid (a-c) (e+g)) (h24 : Avoid (b-d) (-(f+h)))
    (h123 : Avoid (a+b-c) (e-f+g)) (h124 : Avoid (a+b-d) (e-f-h))
    (h134 : Avoid (a-c-d) (e+g-h)) (h234 : Avoid (b-c-d) (g-f-h)) : False := by
  unfold Avoid at *
  grind (branches := 512)

set_option maxHeartbeats 1000000 in
theorem quarter {a b c d e f g h : ℝ}
    (hs : a+b+c+d = 4) (ht : e+f+g+h = 4) (ho : a-b-c+d = 0)
    (h1 : Avoid a e) (h2 : Avoid b (-f)) (h3 : Avoid (-c) g) (h4 : Avoid (-d) (-h))
    (h123 : Avoid (a+b-c) (e-f+g)) (h124 : Avoid (a+b-d) (e-f-h))
    (h134 : Avoid (a-c-d) (e+g-h)) (h234 : Avoid (b-c-d) (g-f-h)) : False := by
  unfold Avoid at *
  grind (branches := 512)

end LogRank.DualBand
