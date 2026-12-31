import SymCostLedger

namespace SymCost
open Finset

/-- Net selections from the one- and two-exception signed orbits in the
    complete exterior algebra of a single abelian source. -/
structure Use (n d r D : ℕ) (P : Finset (Fin n)) where
  M : ℕ
  N : ℕ
  T : ℕ
  size : 2*(d+1)*M + (d+1)*(2*d+1)*N + T ≤ D
  x : Fin n → ℤ
  y : Fin n → Fin n → ℤ
  c : ℤ
  z : ℤ
  xlim : ∀ i, -(M:ℤ) ≤ x i ∧ x i ≤ M
  ylim : ∀ i j, -(N:ℤ) ≤ y i j ∧ y i j ≤ N
  zlim : -(T:ℤ) ≤ z ∧ z ≤ T
  flip : ∀ i j, y i j = y j i
  diag : ∀ i, y i i = 0
  offset : 2*c + 2*(∑ i, x i) + (∑ i, ∑ j, y i j) = 2*z
  row : ∀ i, 2*(x i + ∑ j, y i j) + c = if i ∈ P then (r : ℤ) else -(r:ℤ)

variable {n d r D : ℕ} {P : Finset (Fin n)}
def inside (w : Use n d r D P) (S : Finset (Fin n)) :=
  ∑ i ∈ S, (w.x i + ∑ j ∈ S, w.y i j)

theorem inside_bounds (w : Use n d r D P) (S : Finset (Fin n)) (hs : #S = d+1) :
    -((d:ℤ)+1)*((w.M:ℤ)+d*w.N) ≤ inside w S ∧
      inside w S ≤ ((d:ℤ)+1)*((w.M:ℤ)+d*w.N) := by
  have hi (i : Fin n) (h : i ∈ S) :
      -((w.M : ℤ)+d*w.N) ≤ w.x i + ∑ j ∈ S, w.y i j ∧
       w.x i + ∑ j ∈ S, w.y i j ≤ ((w.M:ℤ)+d*w.N) := by
    have he := card_erase_of_mem h
    rw [hs,Nat.add_sub_cancel] at he
    have hlo := card_nsmul_le_sum (S.erase i) (w.y i) (-(w.N:ℤ))
      (fun j _ => (w.ylim i j).1)
    have hhi := sum_le_card_nsmul (S.erase i) (w.y i) (w.N:ℤ)
      (fun j _ => (w.ylim i j).2)
    rw [he,nsmul_eq_mul,sum_erase S (w.diag i)] at hlo hhi
    constructor <;> linarith [(w.xlim i).1,(w.xlim i).2]
  have hlo := card_nsmul_le_sum S (fun i => w.x i + ∑ j ∈ S, w.y i j)
    (-((w.M : ℤ)+d*w.N)) (fun i h => (hi i h).1)
  have hhi := sum_le_card_nsmul S (fun i => w.x i + ∑ j ∈ S, w.y i j)
    ((w.M : ℤ)+d*w.N) (fun i h => (hi i h).2)
  rw [nsmul_eq_mul,hs,Nat.cast_add,Nat.cast_one] at hlo hhi
  rw [mul_neg,← neg_mul] at hlo
  exact ⟨hlo,hhi⟩

theorem block_equation (w : Use n d r D P) (S : Finset (Fin n)) (v : ℤ) (hs : #S=d+1)
    (h : ∀ i ∈ S, 2*(w.x i + ∑ j, w.y i j) + w.c = v) :
    2*(inside w S + ∑ i ∈ S, ∑ j ∈ Sᶜ, w.y i j) + ((d:ℤ)+1)*w.c = ((d:ℤ)+1)*v := by
  have he (i : Fin n) (hi : i ∈ S) :
      2*((w.x i + ∑ j ∈ S, w.y i j) + ∑ j ∈ Sᶜ, w.y i j) + w.c = v := by
    rw [add_assoc,sum_add_sum_compl]
    exact h i hi
  have hc := sum_congr rfl he
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,sum_const,hs,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hc
  exact hc

theorem orbital_difference (w : Use n d r D P) (hp : #P=d+1) (hn : #Pᶜ=d+1) :
    inside w P - inside w Pᶜ = ((d:ℤ)+1)*r := by
  have h₁ := block_equation w P r hp (fun i hi => by rw [w.row,ite_eq_left hi])
  have h₂ := block_equation w Pᶜ (-(r:ℤ)) hn (fun i hi =>
    by rw [w.row,ite_eq_right (mem_compl.mp hi)])
  have hcomm : (∑ i ∈ Pᶜ, ∑ j ∈ P, w.y i j) = ∑ i ∈ P, ∑ j ∈ Pᶜ, w.y i j := by
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => w.flip j i))
  rw [compl_compl,hcomm] at h₂
  linarith

theorem orbital_bound (w : Use n d r D P) (hp : #P=d+1) (hn : #Pᶜ=d+1) :
    2*(d+1)*r ≤ 4*(d+1)*w.M + 4*(d+1)*d*w.N := by
  have h₁ := orbital_difference w hp hn
  have h₂ := (inside_bounds w P hp).2
  have h₃ := (inside_bounds w Pᶜ hn).1
  have hx : 2*((d:ℤ)+1)*r ≤ 4*((d:ℤ)+1)*w.M + 4*((d:ℤ)+1)*d*w.N := by
    linarith
  exact_mod_cast hx

end SymCost
