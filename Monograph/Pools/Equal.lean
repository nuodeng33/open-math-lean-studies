module

public import Pools.Small

@[expose] public section
namespace MultiplicationBudget.Pools
open Packing Finset
open scoped BigOperators
noncomputable section

variable {S : Type} {h : ℕ} {Y : S → ℕ}

abbrev Entries (h : ℕ) := Fin (h+1) × Bool
abbrev Octet := (Bool × Bool) × Bool

def leaf (i : Fin h) (q : Octet) : Quarters (Entries h) :=
  (((i.succ,q.1.1),q.1.2),q.2)

lemma leaf_injective (h : ℕ) : Function.Injective (Function.uncurry (@leaf h)) := by
  rintro ⟨i,⟨⟨u,v⟩,w⟩⟩ ⟨j,⟨⟨z,s⟩,t⟩⟩ eq
  simpa [Function.uncurry,leaf,and_assoc] using eq

def sameDiff (i : Fin h) (v : Entries h → ℕ) :=
  v (i.succ,false) + v (0,true) = v (i.succ,true) + v (0,false)

def equal (v : Entries h → ℕ) := bit (∀ i : Fin h, sameDiff i v)

def eventAt (Y : S → ℕ) (F : Finset (Quarters (Entries h))) (g : Quarters (Entries h) → ℕ)
    (i : Fin h) (x : Quarters (Entries h) → S) := sameDiff i (pairs (pairs (masked Y F g x)))

variable {F : Finset (Quarters (Entries h))} {g : Quarters (Entries h) → ℕ}
  {i j : Fin h} {q : Octet}

lemma independent {Y : S → ℕ} (ne : j ≠ i) (x : Quarters (Entries h) → S) (a : S) :
    eventAt Y F g j (Function.update x (leaf i q) a) ↔ eventAt Y F g j x := by
  have ne₁ (u v w : Bool) : (((j.succ,u),v),w) ≠ leaf i q := by simp [leaf,ne]
  have ne₂ (u v w : Bool) : ((((0:Fin (h+1)),u),v),w) ≠ leaf i q := by
    exact fun he => (Fin.succ_ne_zero i) (congrArg (fun p => p.1.1.1) he.symm)
  simp only [eventAt,sameDiff,pairs,together,id_eq,masked,Function.update_of_ne (ne₁ _ _ _),
    Function.update_of_ne (ne₂ _ _ _)]

lemma fixes (off : leaf i q ∉ F) (x : Quarters (Entries h) → S) (a b : S)
    (ha : eventAt Y F g i (Function.update x (leaf i q) a))
    (hb : eventAt Y F g i (Function.update x (leaf i q) b)) : Y a = Y b := by
  rcases q with ⟨⟨u,v⟩,w⟩
  cases u <;> cases v <;> cases w <;>
    simp [eventAt,sameDiff,pairs,together,masked,leaf,Function.update,
      Ne.symm (Fin.succ_ne_zero i)] at off ha hb <;>
    simp only [ite_eq_right off] at ha hb <;> omega

end
end MultiplicationBudget.Pools
