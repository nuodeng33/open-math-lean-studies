import SymCostJoint

namespace SymCost
open Finset

variable {n d r D k N : ℕ} {P : Finset (Fin n)}

def rowCharge (w : Use n d r D P) (i : Fin n) : ℤ :=
  2*(w.x i).natAbs + (∑ j, ((w.y i j).natAbs:ℤ)) + (d:ℤ)*w.N

theorem local_charge (w : Use n d r D P) (S : Finset (Fin n)) (hs : #S=d+1)
    (i : Fin n) (hi : i ∈ S) :
    -rowCharge w i ≤ 2*(w.x i + ∑ j ∈ S, w.y i j) ∧
      2*(w.x i + ∑ j ∈ S, w.y i j) ≤ rowCharge w i := by
  have he := card_erase_of_mem hi
  rw [hs,Nat.add_sub_cancel] at he
  have hlo := card_nsmul_le_sum (S.erase i) (w.y i) (-(w.N:ℤ))
    (fun j _ => (w.ylim i j).1)
  have hhi := sum_le_card_nsmul (S.erase i) (w.y i) (w.N:ℤ)
    (fun j _ => (w.ylim i j).2)
  rw [he,nsmul_eq_mul,sum_erase S (w.diag i)] at hlo hhi
  rw [mul_neg] at hlo
  have ha := sum_le_sum_of_subset_of_nonneg (f:=fun j => ((w.y i j).natAbs:ℤ))
    (subset_univ S) (fun _ _ _ => Nat.cast_nonneg _)
  have hu := sum_le_sum (s:=S) (f:=w.y i) (g:=fun j => ((w.y i j).natAbs:ℤ))
    (fun _ _ => by omega)
  have hv := sum_le_sum (s:=S) (f:=fun j => -(w.y i j)) (g:=fun j => ((w.y i j).natAbs:ℤ))
    (fun _ _ => by omega)
  rw [sum_neg_distrib] at hv
  unfold rowCharge
  omega

theorem cost_charge (w : Use n d r D P) (hp : #P=d+1) (hn : #Pᶜ=d+1) :
    (d+1)*r ≤ netCost w + (d+1)*d*w.N := by
  have hu := sum_le_sum (s:=P) (fun i hi => (local_charge w P hp i hi).2)
  have hv := sum_le_sum (s:=Pᶜ) (fun i hi => (local_charge w Pᶜ hn i hi).1)
  rw [← mul_sum] at hu
  rw [← mul_sum,sum_neg_distrib] at hv
  have he : 2*(((d:ℤ)+1)*r) ≤ ∑ i, rowCharge w i := by
    rw [← orbital_difference w hp hn,← sum_add_sum_compl P]
    unfold inside
    linarith only [hu,hv]
  have hsize := card_add_card_compl P
  rw [hp,hn,Fintype.card_fin] at hsize
  unfold rowCharge at he
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_sum,← congrArg (fun x : ℕ => (x:ℤ)) hsize] at he
  have hcast : 2*((d+1)*r) ≤ 2*(∑ i, (w.x i).natAbs) + (∑ i, ∑ j, (w.y i j).natAbs)
      + (d+1+(d+1))*(d*w.N) := by exact_mod_cast he
  rw [show (d+1+(d+1))*(d*w.N)=2*((d+1)*d*w.N) by ring] at hcast
  unfold netCost
  omega

theorem spare_double (w : Use n d r D P) (hp : #P=d+1) (hn : #Pᶜ=d+1) :
    (d+1)*(r+w.N) ≤ D := by
  have hh := ledger_width (ledger w hp hn)
  change (r+1)/2 ≤ w.M + d*w.N at hh
  have he : (d+1)*(2*(w.M+d*w.N)+w.N)=2*(d+1)*w.M+(d+1)*(2*d+1)*w.N := by ring
  calc
    _ ≤ (d+1)*(2*(w.M+d*w.N)+w.N) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ D := by rw [he];have := w.size;omega

theorem count_double (w : Use n d r D P) (hp : #P=d+1) (hn : #Pᶜ=d+1)
    (h : D < (d+1)*(r+N+1)) : w.N ≤ N := by
  have he := Nat.lt_of_mul_lt_mul_left ((spare_double w hp hn).trans_lt h)
  omega

theorem trade_bound (hp : #P=d+1) (hn : #Pᶜ=d+1)
    (h : D < (d+1)*(r+N+1)) (hj : Joint d r D k P) :
    (d+1)*r ≤ k + (d+1)*d*N := by
  obtain ⟨w,hw⟩ := hj
  exact (cost_charge w hp hn).trans (Nat.add_le_add hw
    (Nat.mul_le_mul_left _ (count_double w hp hn h)))

end SymCost
