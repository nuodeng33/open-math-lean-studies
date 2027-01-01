import JpCash

noncomputable section

open Finset Classical
namespace Jump

theorem assemble {I : Type} {s : Finset I} {w : I → Atom} {p M d cap : ℕ}
    (size : s.card ≤ cap) (v : Pivot s w p M) (hw : Vanishes s w)
    (ok : Legal d s w) (pr : Primitive s w) (ih : Rec d cap s.card) :
    Fill d cap (budget s.card) (∑ i ∈ s, (w i).cash) := by
  obtain ⟨y,mpos,least⟩ := row_optimum v hw pr
  let B := row s w p M y
  let R := rest s w p M y
  let S := (K p).erase 0
  let f := fun u => (B u).card
  have dv := orbit_div (y:=y) v ok (fun u hu => card_pos.mp (mpos.trans (least u hu)))
  have bn (u : G) (hu : u ∈ S) : f 0 ≤ f u := least u (mem_of_mem_erase hu)
  have ss : S.card = p-1 := by
    rw [card_erase_of_mem (zeroK v.prime.pos),cardK v.prime.pos]
  have rp : 1 ≤ R.card := rest_pos v y
  have fp : 1 ≤ f 0 := mpos
  have htot : R.card + f 0 + (∑ u ∈ S, f u) = s.card := rest_length v y
  have smaller (u : G) (hu : u ∈ S) : f u + f 0 < s.card := by
    have h := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hu
    omega
  have shorter : R.card + f 0 < s.card := by
    have hp := v.prime.two_le
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < S.card by omega)
    have lt := bn u hu
    have h := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) hu
    omega
  let a := fun u => ∑ i ∈ B u, (w i).cash
  let b := fun u => ∑ i ∈ B 0, ((w i).shift u).cash
  have h₁ := fill_sum (d:=d) S (fun u => fee p (f u+f 0)) (fun u => a u - b u)
    (fun u hu => pay_one (y:=y) v ok hw dv ih (mem_of_mem_erase hu) (smaller u hu))
  have h₂ := rest_paid (y:=y) v hw ok ih shorter
  have limit : p < cap := by
    have h : S.card ≤ ∑ u ∈ S, f u := by
      simpa using sum_le_sum (s:=S) (f:=fun _ => 1) (g:=f) (fun u hu => fp.trans (bn u hu))
    omega
  have h₃ := shifts_cash v.prime dv limit (B 0) w
    (fun _ h => (mem_filter.mp (row_in_fine h)).2)
    (fun i h => ok i (row_sub _ _ _ _ _ _ h))
  have full := (h₁.plus h₂).plus h₃.neg
  have price := orbit_budget S f v.prime.two_le ss fp rp bn
  rw [htot] at price
  have cash := full.inc price
  have eq : a 0 = b 0 := by simp [a,b,Atom.shift]
  rw [split_cash v.prime a b _ _ eq] at cash
  unfold a B at cash
  rwa [rest_sum v y] at cash

end Jump
