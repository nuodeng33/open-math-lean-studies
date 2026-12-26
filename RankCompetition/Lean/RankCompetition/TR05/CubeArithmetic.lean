module

public import RankCompetition.TR05.GroupMinors

/-!
Increasing the mode sizes preserves the binary budget bound
when no one mode by itself is as large as the rank.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Binary

open RankCompetition.TR05.Group
variable {d k j : ℕ}

theorem product_lower {I : Type} (s : Finset I) (z : I → ℕ) {r : ℕ}
    (h : ∀ i, z i ≤ r) :
    let N := ∏ i ∈ s, (2+z i)
    let H := ∑ i ∈ s, z i
    let A := 2^s.card
    A * (2+H) ≤ 2*N ∧ A * (8+4*H+H^2) ≤ 8*N + A*r*H := by
  induction s using Finset.induction with
  | empty => norm_num
  | @insert i s hi ih =>
    simp only [prod_insert hi,sum_insert hi,card_insert_of_notMem hi,pow_succ]
    dsimp only at ih
    let N := ∏ j ∈ s, (2+z j)
    let H := ∑ j ∈ s, z j
    let A := 2^s.card
    obtain ⟨h₁,h₂⟩ := ih
    change A*(2+H) ≤ 2*N at h₁
    change A*(8+4*H+H^2) ≤ 8*N + A*r*H at h₂
    change A*2*(2+(z i+H)) ≤ 2*((2+z i)*N) ∧
      A*2*(8+4*(z i+H)+(z i+H)^2) ≤ 8*((2+z i)*N)+A*2*r*(z i+H)
    have hh : A ≤ N := by nlinarith only [h₁, Nat.zero_le (A*H)]
    constructor
    · nlinarith only [h₁, Nat.mul_le_mul_left (z i) hh]
    nlinarith only [h₂,Nat.mul_le_mul_left (z i) h₁,Nat.mul_le_mul_left (A*z i) (h i)]

theorem product_shift {h N A r : ℕ}
    (hl : A*(2+h) ≤ 2*N) (hu : A*(8+4*h+h^2) ≤ 8*N + A*r*h)
    (hA : 16 ≤ A) :
    2*A + A*h + 4*h^2 ≤ 2*N + 4*r*h := by
  by_cases h' : h^2 ≤ r*h
  · nlinarith only [hl,h']
  have hx : 16*(h^2-r*h) ≤ A*(h^2-r*h) :=
    Nat.mul_le_mul_right _ hA
  have hy : h^2 = h^2-r*h+r*h := (Nat.sub_add_cancel (by omega)).symm
  nlinarith only [hu,hx,congrArg (fun t => A*t) hy,hy]

theorem constant_bound (d : ℕ) (hd : 14 ≤ d) :
    4*(4*d+1) ≤ 2^d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih => rw [pow_succ];omega

theorem larger_modes {r : ℕ} {n : Fin d → ℕ} (hd : 14 ≤ d)
    (hr : r*(d+1) ≤ 2^d) (hn : ∀ i, 2 ≤ n i) (hs : ∀ i, n i ≤ r)
    (hB : ((r+1)/2 - 1 + d)*(2*d+1) < 2^d) :
    let h := ∑ i, (n i-1)
    ((r+1)/2 - 1 + h)*(2*h+1) < ∏ i, n i := by
  let z (i) := n i - 2
  have hp := product_lower univ z (r:=r) (fun i => by unfold z;have := hs i;omega)
  have hz (i) : 2+z i = n i := by unfold z;have := hn i;omega
  simp only [hz,card_univ,Fintype.card_fin] at hp
  have ht := constant_bound d hd
  have hu := product_shift hp.1 hp.2 (by omega)
  have h₂ : ∑ i, (n i-1) = d + ∑ i, z i := by
    simp_rw [show ∀ i, n i-1 = 1+z i from fun i => by have := hz i;omega]
    simp [sum_add_distrib]
  dsimp only
  rw [h₂]
  have hb : 2*(2*((r+1)/2-1)+4*d+1)+4*r ≤ 2^d := by
    have hq : 12*r ≤ 2^d := by
      rw [mul_comm]
      exact le_trans (Nat.mul_le_mul_left r (show 12 ≤ d+1 by omega)) hr
    omega
  nlinarith only [hB,hu,Nat.mul_le_mul_right (∑ i, z i) hb]

end RankCompetition.TR05.Binary
