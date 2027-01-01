import JpShift

noncomputable section

open Finset Classical
namespace Jump

variable {I : Type} {s : Finset I} {w : I → Atom} {p M d cap : ℕ} {u y : G}

theorem Atom.cash_eq_mask (a : Atom) (one : a.n = 1) : a.cash = a.mask := by
  ext t
  by_cases eq : t = a.x <;> simp [mask,cash,unitAt,one,eq]

theorem Atom.free (a : Atom) (r : Atom.regular d a) (pp : p.Prime) :
    Atom.regular d (lift p a) := by
  refine ⟨Nat.mul_pos pp.pos r.1,?_,r.2.2⟩
  change d • p • a.x = 0
  rw [smul_comm,r.2.1,smul_zero]

theorem pay_one (v : Pivot s w p M) (ok : Legal d s w)
    (hw : Vanishes s w) (dv : p ∣ d) (ih : Rec d cap s.card)
    (hu : u ∈ K p)
    (len : (row s w p M y u).card + (row s w p M y 0).card < s.card) :
    Fill d cap (fee p ((row s w p M y u).card + (row s w p M y 0).card))
      ((∑ i ∈ row s w p M y u, (w i).cash) -
       ∑ i ∈ row s w p M y 0, ((w i).shift u).cash) := by
  have eq := row_mask v hw y hu
  by_cases p2 : p = 2
  · have a : (∑ i ∈ row s w p M y u, (w i).cash) =
        ∑ i ∈ row s w p M y u, (w i).mask :=
      sum_congr rfl (fun i hi => Atom.cash_eq_mask _ (v.dyadic p2 i (row_in_fine hi)))
    have b : (∑ i ∈ row s w p M y 0, ((w i).shift u).cash) =
        ∑ i ∈ row s w p M y 0, ((w i).shift u).mask :=
      sum_congr rfl (fun i hi => Atom.cash_eq_mask _ (v.dyadic p2 i (row_in_fine hi)))
    rw [a,b,eq, sub_self]
    exact Fill.zero.inc (Nat.zero_le _)
  · have a : Legal d (row s w p M y u) w :=
      fun i hi => ok i (row_sub _ _ _ _ _ _ hi)
    have b : Legal d (row s w p M y 0) w :=
      fun i hi => ok i (row_sub _ _ _ _ _ _ hi)
    have out := combine ih len a (shift_legal v.prime dv b hu)
      (by simp [Atom.flip_mask,sum_neg_distrib,eq])
    simpa [Atom.flip_cash, sum_neg_distrib, sub_eq_add_neg,fee,p2] using out

end Jump
