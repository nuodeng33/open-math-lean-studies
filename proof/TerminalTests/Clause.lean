module

public import TerminalTests.Uniform

@[expose] public section
namespace MultiplicationBudget.TerminalTests
open Pools WitnessCodes Finset
noncomputable section

open scoped BigOperators
variable {r : ℕ} {S : Type} {Y : S → ℕ}
    {F : Finset (Fin r)} {U V : Fin r → Finset (Fin r)} {i j : Fin r}

abbrev Labels (r : ℕ) := Fin r × Bool
abbrev Coordinates (r : ℕ) := Quarters (Labels r)

def position (i : Fin r) (q : Octet) : Coordinates r := (((i,q.1.1),q.1.2),q.2)

lemma one_to_one (r : ℕ) : Function.Injective (Function.uncurry (@position r)) := by
  rintro ⟨i,⟨⟨u,v⟩,w⟩⟩ ⟨j,⟨⟨z,s⟩,t⟩⟩ eq
  simpa [Function.uncurry,position,and_assoc] using eq

def delta (v : Labels r → ℕ) (i : Fin r) : ℤ :=
  (v (i,false):ℤ)-v (i,true)

def demand (U V : Fin r → Finset (Fin r)) (v : Labels r → ℕ) (i : Fin r) :=
  (∑ j ∈ U i, delta v j)-(∑ j ∈ V i, delta v j)

def succeeds (F : Finset (Fin r)) (U V : Fin r → Finset (Fin r)) (v : Labels r → ℕ) :=
  bit (∀ i ∉ F, delta v i = demand U V v i)

def readout (Y : S → ℕ) (B : Finset (Coordinates r)) (g : Coordinates r → ℕ)
    (x : Coordinates r → S) := pairs (pairs (masked Y B g x))

def clause (Y : S → ℕ) (B : Finset (Coordinates r)) (g : Coordinates r → ℕ)
    (U V : Fin r → Finset (Fin r)) (i : Fin r) (x : Coordinates r → S) :=
  delta (readout Y B g x) i = demand U V (readout Y B g x) i

variable {B : Finset (Coordinates r)} {g : Coordinates r → ℕ} {q : Octet}

lemma apart (ne : j ≠ i) (x : Coordinates r → S) (a : S) :
    delta (readout Y B g (Function.update x (position i q) a)) j =
      delta (readout Y B g x) j := by
  have n (u v w : Bool) : (((j,u),v),w) ≠ position i q := by simp [position,ne]
  simp only [delta,readout,pairs,together,id_eq,masked,Function.update_of_ne (n _ _ _)]

lemma unaffected (hu : U j ⊆ F) (hv : V j ⊆ F) (hi : i ∉ F)
    (x : Coordinates r → S) (a : S) :
    demand U V (readout Y B g (Function.update x (position i q) a)) j =
      demand U V (readout Y B g x) j := by
  unfold demand
  congr 1
  · exact sum_congr rfl (fun k h => apart (i := i) (j := k) (fun eq => hi (eq ▸ hu h)) _ _)
  exact sum_congr rfl (fun k h => apart (i := i) (j := k) (fun eq => hi (eq ▸ hv h)) _ _)

lemma stable (hu : U j ⊆ F) (hv : V j ⊆ F) (hi : i ∉ F) (ne : j ≠ i)
    (x : Coordinates r → S) (a : S) :
    clause Y B g U V j (Function.update x (position i q) a) ↔ clause Y B g U V j x := by
  rw [clause,clause,apart ne,unaffected hu hv hi]

end
end MultiplicationBudget.TerminalTests
