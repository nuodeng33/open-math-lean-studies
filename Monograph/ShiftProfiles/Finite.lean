module

public import ShiftProfiles.Terminal

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule Slots
open Variations.Route ReverseBounds

variable {K : Type} [Field K] [CharZero K] {P : Route K}
  {b m r n a t l q J B D N s : ℕ} {p : K[X]} {d : ℝ} {A : ℕ → ℝ}

structure Parameters (m r a l q J B D N t s : ℕ) (d : ℝ) (A : ℕ → ℝ) : Prop where
  targets : Targets m r a l J B D d A
  wide : 4*a ≤ m
  pn : 0 < N
  pay : 2*(totalCost m-r) ≤ a*N
  fit : 2*(20*N+t*(18*N)) ≤ a
  big : (r:ℝ) < A q
  goal : (s:ℝ)*(2*r+1) ≤ A q
  stop : (N:ℝ) < (3/2:ℝ)^t*((s:ℝ)-1)
  order : q ≤ J
  room : (l:ℝ)*(↑(5*N:ℕ)+(B:ℝ)) < ((J-q:ℕ):ℝ)*d

lemma cost_mono (hn : n ≤ m) : totalCost n ≤ totalCost m := by
  unfold totalCost
  have := Nat.pow_le_pow_left hn 2
  omega

lemma Parameters.length (h : Parameters m r a l q J B D N t s d A)
    (hn : n ≤ m) (hr : r ≤ totalCost n) : m-a ≤ n := by
  have room := h.wide
  have pay := h.pay
  have le : N ≤ m := by have := h.fit;omega
  have short := Nat.mul_le_mul_left a le
  by_contra! bad
  have larger : (n+a)*m ≤ m*m := Nat.mul_le_mul_right _ (by omega)
  have lower := Nat.mul_le_mul_left n hn
  rw [Nat.add_mul] at larger
  unfold totalCost at pay hr
  have cost : 2*(m^2+4*m+1) ≤ a*N+2*r := by omega
  have lt : n < m := by omega
  nlinarith only [lt,cost,larger,lower,short,hr]

theorem finite_estimate (valid : P.Valid b n) (hn : n ≤ m) (hit : p ∈ P.V n)
    (hd : p.natDegree = r) (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val))
    (params : Parameters m r a l q J B D N t s d A) (z : ℝ) :
    (2*(l:ℝ)*z-2*d-l)*((m:ℝ)-4*a) - J*(l:ℝ)*z^2 + r ≤ totalCost m := by
  have paid := valid.charges_le hit hd hi
  have upper := cost_mono hn
  have room := params.wide
  have short := params.length hn (by omega)
  have fit := params.fit
  have bound := params.pay
  have tail : m-2*a+a ≤ n := by omega
  have late : m-3*a ≤ n := by omega
  have pay : 2*(totalCost n-r) ≤ a*N := by omega
  have small : ∀ i, a ≤ i → i < m-3*a → ¬ Wide r (5*N) (P.V i) (A q) := by
    intro i ai it
    exact terminal valid hit hd hi params.pn (by omega) tail pay fit (by omega)
      params.big params.goal params.stop
  obtain ⟨f,fill⟩ := assign (show 0 ≤ d from
    le_trans (by positivity) params.targets.room.le) (P.loss ⊤) a l (m-3*a)
  have cap := limited_slots valid hn params.targets fill late params.order params.room small
  have lower := Slots.cost fill cap (by omega) z
  have val : (((m-3*a:ℕ):ℝ)-a) = (m:ℝ)-4*a := by
    rw [Nat.cast_sub (by omega : 3*a ≤ m)]
    push_cast
    ring
  rw [val] at lower
  have less : (∑ i ∈ Finset.range (m-3*a), P.loss ⊤ i) ≤ P.charges n :=
    Finset.sum_le_sum_of_subset (Finset.range_mono late)
  have total : (∑ i ∈ Finset.range (m-3*a), (P.loss ⊤ i:ℝ)) + r ≤ totalCost m := by
    exact_mod_cast (show (∑ i ∈ Finset.range (m-3*a), P.loss ⊤ i)+r ≤ totalCost m by omega)
  linarith only [lower,total]

theorem finite_bound (h : IndependentPoint b m r)
    (params : Parameters m r a l q J B D N t s d A) (z : ℝ) :
    (2*(l:ℝ)*z-2*d-l)*((m:ℝ)-4*a) - J*(l:ℝ)*z^2 + r ≤ totalCost m := by
  obtain ⟨K,_,_,p,n,V,hn,hist,hit,hd,hi⟩ := h.history
  obtain ⟨P,valid,rfl⟩ := exists_route hist
  exact finite_estimate valid hn hit hd hi params z

end
end MultiplicationBudget.ShiftProfiles
