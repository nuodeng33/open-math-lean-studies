module

public import LogRank.FrontierTiers

/-! A weighted rank reduction needs only one orientation. The other input stays unrestricted. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


variable [Fintype X] {f : X → Y → Bool}

def WideChoice (f : X → Y → Bool) (N d : ℕ) :=
  Offers (fun (i : Fin (N+1)) A => detCommComplexity (strip f A)+i.val ≤ d)
    (fun i => 2^i.val)

theorem WideChoice.bound (hw : WideChoice f N d) (hx : Fintype.card X < 2^t)
    (ht : 2*t ≤ 2^h) (hn : N+1 ≤ 2^b) : detCommComplexity f ≤ b+(h+d) := by
  obtain ⟨F,hf,hc⟩ := Offers.cover hw univ (by simpa using hx)
  have he (i : Fin (N+1)) : (F i).card ≤ 2^(i.val+h) := by
    rw [pow_add]
    exact (hf i).1.trans (Nat.mul_le_mul_left _ ht)
  choose L hl hv using fun i => tier (F i) (he i) (f := f) (d := d) (hf i).2
  choose msg hm using fun x => hc x (mem_univ x)
  obtain ⟨P,hP,hg⟩ := sendLeft (show Fintype.card (Fin (N+1)) ≤ 2^b by simpa) msg L hl
  exact Computes.cost_le ⟨P,funext fun x => funext fun y => (hg x y).trans (hv _ _ (hm x) y),hP⟩

end LogRank.Frontier
