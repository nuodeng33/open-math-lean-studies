module

public import RankCompetition.TR05.BandCases

/-!
Once the order is at least fourteen, growing any mode from two
to at most the order plus two preserves the cubic capacity estimate.
The estimates apply separately to each increase in mode size.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

open RankCompetition.TR05.Group.Block
namespace Search
variable {d a k t : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} {l : List ℕ}

def cost (u : ℕ) := 4*u^2*(1+u)

theorem rate {h t : ℕ} (hh : 14 ≤ h) (ht : t ≤ h) :
    2 * cost (h+t) ≤ (2+t) * cost h := by
  have hu : 2 * (h+t)^3 ≤ (2+t)*h^3 := by
    obtain ⟨a,ha⟩ : ∃ a, h=t+a := ⟨h-t,by omega⟩
    have h₀ : 2*(h+t)^3 ≤ 2*h^3 + 14*t*h^2 := by rw [ha];ring_nf;omega
    have h₁ := Nat.mul_le_mul_right (t*h^2) hh
    nlinarith only [h₀,h₁]
  have hv : 2*(h+t)^2 ≤ (2+t)*h^2 := by
    have h₀ := Nat.mul_le_mul_left t ht
    have h₁ := Nat.mul_le_mul_right (t*h) hh
    nlinarith only [h₀,h₁,Nat.zero_le (t*h)]
  unfold cost
  nlinarith only [hu,hv]

theorem spread (hd : 14 ≤ d) (hn : ∀ i, 2 ≤ n i) (hu : ∀ i, n i ≤ d+2)
    (S : Finset (Fin d)) :
    2^S.card * cost (d + ∑ i ∈ S, (n i - 2)) ≤ (∏ i ∈ S, n i) * cost d := by
  induction S using Finset.induction with
  | empty => simp
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,pow_succ,prod_insert hi,sum_insert hi,
      show d+(n i-2+∑ j ∈ S, (n j-2)) = d+(∑ j ∈ S, (n j-2))+(n i-2) by omega]
    let h := d+∑ j ∈ S, (n j-2)
    have hh : d ≤ h := Nat.le_add_right _ _
    have he : 2 * cost (h+(n i-2)) ≤ n i * cost h := by
      have ht := rate (h:=h) (t:=n i-2) (by omega) (by have := hu i; omega)
      rwa [show 2 + (n i-2) = n i by have := hn i;omega] at ht
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ he).trans ?_
    rw [mul_left_comm,mul_assoc (n i)]
    exact Nat.mul_le_mul_left _ ih

theorem large (hd : 14 ≤ d) (hn : ∀ i, 2 ≤ n i) (hu : ∀ i, n i ≤ d+2)
    (hc : cost d ≤ 2^d) :
    cost (∑ i, (n i - 1)) ≤ ∏ i, n i := by
  have ht := spread hd hn hu univ
  have he : ∑ i, (n i-1) = d + ∑ i, (n i-2) := by
    calc
      _ = ∑ i, (1+(n i-2)) := sum_congr rfl fun i _ => by have := hn i;omega
      _ = _ := by simp [sum_add_distrib]
  rw [card_univ,Fintype.card_fin] at ht
  rw [he]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^d by positivity)
  exact ht.trans ((Nat.mul_le_mul_left _ hc).trans (mul_comm _ _).le)

end Search

end RankCompetition.TR05.Confluence.Band
