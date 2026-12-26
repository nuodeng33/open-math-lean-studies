module

public import RankCompetition.TR05.BandRoute

/-!
Two size estimates for a product of factors of size at least two.
The excess above two enters linearly in the first estimate.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Bundles

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence RankCompetition.TR05.Confluence.Band

variable {d l q h M : ℕ} {n : Fin d → ℕ} {T : Finset (Fin d)}

theorem tall (hn : ∀ i, 2 ≤ n i) (T : Finset (Fin d)) : T.card ≤ height n T := by
  have hu : ∑ _i ∈ T, 1 ≤ height n T :=
    sum_le_sum (fun i _ => show 1 ≤ n i - 1 by have := hn i;omega)
  simpa using hu

theorem excess_step {c : ℕ} (hc : 2 ≤ c) (hh : l ≤ h)
    (hu : 2^l*(h+2) ≤ 2*M + 2^l*l) :
    2^(l+1)*(c-1+h+2) ≤ 2*(c*M) + 2^(l+1)*(l+1) := by
  have h₁ := Nat.mul_le_mul_left c hu
  have h₂ := Nat.mul_le_mul_left (2^l) (Nat.mul_le_mul_left (c-2) hh)
  obtain ⟨x,rfl⟩ : ∃ x, c=x+2 := ⟨c-2,by omega⟩
  rw [pow_succ,show x+2-1=x+1 by omega]
  rw [Nat.add_sub_cancel] at h₂
  nlinarith only [h₁,h₂]

theorem excess (hn : ∀ i, 2 ≤ n i) (T : Finset (Fin d)) :
    2^T.card*(height n T+2) ≤ 2*size n T + 2^T.card*T.card := by
  induction T using Finset.induction_on with
  | empty => simp [height,size]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,height,size,sum_insert hi,prod_insert hi]
    exact excess_step (hn i) (tall hn S) ih

theorem volume (hn : ∀ i, 2 ≤ n i) (hl : 2 ≤ T.card) :
    2^T.card*height n T ≤ T.card*size n T := by
  have h₁ := Nat.mul_le_mul_left T.card (excess hn T)
  have h₃ : (T.card-2)+2 = T.card := Nat.sub_add_cancel hl
  have h₅ : T.card*T.card + 2*height n T ≤ T.card*height n T + 2*T.card := by
    let t := T.card-2
    have he : t+2 = T.card := h₃
    have hc := tall hn T
    rw [← he] at hc ⊢
    nlinarith only [Nat.mul_le_mul_left t hc]
  nlinarith only [h₁,Nat.mul_le_mul_left (2^T.card) h₅]

theorem growth (hl : 8 ≤ l) : (l+2)*(2*l+1) ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ]
    nlinarith

theorem charge (hl : 4 ≤ l) (hq : 0 < q) (ht : 12 ≤ l+1+q) :
    (l+1+q)*(2*l+1) ≤ q*2^l := by
  by_cases he : 8 ≤ l
  · have h := Nat.mul_le_mul_left q (growth he)
    have hv : l+1+q ≤ q*(l+2) := by nlinarith
    exact (Nat.mul_le_mul_right _ hv).trans (by rw [mul_assoc];exact h)
  interval_cases l <;> norm_num <;> omega

theorem surplus (hl : 4 ≤ l) (hq : 0 < q) (ht : 12 ≤ l+1+q)
    (hh : l ≤ h) (hv : 2^l*h ≤ l*M) :
    (l+1+q)*(2*h+1) ≤ q*M := by
  have h₁ := Nat.mul_le_mul_right h (charge hl hq ht)
  have h₂ := Nat.mul_le_mul_left q hv
  have h₃ := Nat.mul_le_mul_left (l+1+q) hh
  apply le_of_mul_le_mul_left _ (show 0 < l by omega)
  nlinarith only [h₁,h₂,h₃]

end RankCompetition.TR05.Bundles
