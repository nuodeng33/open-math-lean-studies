module

public import RankCompetition.NR01.GaleSweepSound
public import RankCompetition.NR01.GaleSweepGeometry

/-!
Half-open intervals keep the roster split auditable. Each singleton uses the checking theorem on the actual board and the recorded deck.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

def Excluded (u v : ℕ) : Prop :=
  ∀ i : Fin 276, u ≤ i.val → i.val < v → Impossible (board i)

theorem Excluded.join {u v w : ℕ} (h₁ : Excluded u v) (h₂ : Excluded v w) :
    Excluded u w := by
  intro i hi hj
  rcases lt_or_ge i.val v with hu|hu
  · exact h₁ i hi hu
  exact h₂ i hu hj

theorem Excluded.atIndex (i : Fin 276) (h : Impossible (board i)) :
    Excluded i.val (i.val+1) := by
  intro j ha hb
  rw [show j = i by ext;omega]
  exact h

theorem single (i : Fin 276) (p : Raw.Plan) (ys : List Raw.Pivot)
    (h : (compare (board i) p.deck && allRejected p) = true)
    (hs : Raw.checked p ys) : Excluded i.val (i.val+1) :=
  Excluded.atIndex i (certified (board i) p ys h hs)

end RankCompetition.NR01.Gale.Sweep
