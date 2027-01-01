import JpRemainder

noncomputable section

open Finset Classical
namespace Jump

variable {I : Type} {s : Finset I} {w : I → Atom} {p M d cap : ℕ} {u y : G}

theorem split_cash (pp : p.Prime) (a b : G → E) (r l : E) (eq : a 0 = b 0) :
    (∑ u ∈ (K p).erase 0, (a u - b u)) + (r+l) + -(l - ∑ u ∈ K p, b u) =
      r + ∑ u ∈ K p, a u := by
  rw [sum_sub_distrib,← add_sum_erase (K p) b (zeroK pp.pos),
     ← add_sum_erase (K p) a (zeroK pp.pos),eq]
  abel

theorem shifts_cash (pp : p.Prime) (dv : p ∣ d) (limit : p < cap)
    (s : Finset I) (w : I → Atom) (f : ∀ i ∈ s, ¬p ∣ (w i).n) (ok : Legal d s w) :
    Fill d cap (s.card*(p-1))
      ((∑ i ∈ s, (Atom.lift p (w i)).cash) -
          ∑ u ∈ K p, ∑ i ∈ s, ((w i).shift u).cash) := by
  have t := fill_sum (d:=d) (cap:=cap) s (fun _ => p-1)
    (fun i => (Atom.lift p (w i)).cash - ∑ u ∈ K p, ((w i).shift u).cash)
    (fun i hi => Atom.lift_paid pp dv limit (w i) (f i hi) (ok i hi))
  rw [sum_sub_distrib, sum_comm (s:=s) (t:=K p)] at t
  simpa using t

theorem rest_paid (v : Pivot s w p M) (hw : Vanishes s w)
    (ok : Legal d s w) (ih : Rec d cap s.card)
    (len : (rest s w p M y).card + (row s w p M y 0).card < s.card) :
    Fill d cap (budget ((rest s w p M y).card + (row s w p M y 0).card))
      ((∑ i ∈ rest s w p M y, (w i).cash) +
        ∑ i ∈ row s w p M y 0, (Atom.lift p (w i)).cash) := by
  apply combine ih len (w:=w) (v:=fun i => Atom.lift p (w i))
  · exact fun i hi => ok i (mem_sdiff.mp hi).1
  · exact fun i hi => Atom.free _ (ok i (row_sub _ _ _ _ _ _ hi)) v.prime
  · exact rest_masks v hw y

end Jump
