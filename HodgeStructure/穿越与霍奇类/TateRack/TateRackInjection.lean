import TateRackRatio
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

namespace TateRack

def InPos (q k : ℕ) := Fin (q.choose 2) × Fin ((q-2).choose k)
def OutPos (q i k : ℕ) := Fin (q.choose (k+i))

theorem start_count (q k : ℕ) : Fintype.card (Fin (q.choose 2) × Fin ((q-2).choose k)) =
    starts q k := by simp [starts]

theorem allocate {q i k : ℕ} (hc : starts q k ≤ finishes q i k) :
    Nonempty (InPos q k ↪ OutPos q i k) := by
  unfold InPos OutPos
  apply Function.Embedding.nonempty_of_card_le
  rwa [start_count, Fintype.card_fin]

theorem disjoint {q i : ℕ} (U : ℕ → Prop)
    (ha : ∀ k, U k → starts q k ≤ finishes q i k) :
    Nonempty ((Σ k : Subtype U, InPos q k) ↪
               (Σ k : Subtype U, OutPos q i k)) := by
  classical
  let f (k : Subtype U) := Classical.choice (allocate (ha k.1 k.2))
  refine ⟨⟨fun x => ⟨x.1, f x.1 x.2⟩, ?_⟩⟩
  rintro ⟨k,x⟩ ⟨l,y⟩ eq
  have h : k = l := congrArg Sigma.fst eq
  subst l
  have ht : f k x = f k y := eq_of_heq (Sigma.mk.inj eq).2
  rw [(f k).injective ht]

end TateRack
