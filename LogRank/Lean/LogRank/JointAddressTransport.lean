module

public import LogRank.JointAddressEncoding

/-! Pull a response on a rectangle back to all pairs of words at the same price and with exactly the pulled-back errors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairBlock Angle SlotMove SlotMenu SlotMix PairLaw
variable {D L M T : Type} {s g ℓ : ℕ} {t ε : ℝ}

variable {R : Finset (X × Letters m d)} {S : Finset (Y × Letters m d)}
  {x : X} {y : Y} [Fintype I] [Fintype J]
  {P : Matrix ↥R I ℝ} {Q : Matrix ↥S J ℝ} {F : ↥R → ↥S → ℝ}

theorem transport (a : Encoding R x b) (c : Encoding S y b)
    (q : Fin m) (hl : Lift F P Q t) :
    ∃ G : Letters m d → Letters m d → ℝ, Lift G (a.mask P) (c.mask Q) t ∧
      ∀ u v, |entry (u q) (v q) - G u v| =
        |entry ((a.point u).val.2 q) ((c.point v).val.2 q) - F (a.point u) (c.point v)| := by
  have ht := twist (ProductRate.pull hl a.point c.point) a.pick c.pick
    (fun u j => entry (u q) (c.move j q))
    (fun v i => entry (a.move i q) ((c.point v).val.2 q))
    (fun _ _ => entry_sq _ _) (fun _ _ => entry_sq _ _)
  exact ⟨_,ht,fun u v => error (u q) (v q) (a.move (a.pick u) q) (c.move (c.pick v) q)
    (F (a.point u) (c.point v))⟩

end LogRank.JointAddress
