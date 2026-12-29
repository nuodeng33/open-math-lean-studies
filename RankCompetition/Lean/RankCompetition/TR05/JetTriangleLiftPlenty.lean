module

public import RankCompetition.TR05.JetTwinVolume

/-!
Past the first large value of the sum of short dimensions, the volume inequality alone suffices.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Triangle.Lift

variable {a b c j l w u t r q k z : ℕ}
variable {d D P : ℕ} {n : Fin d → ℕ} {T : Finset (Fin d)}

theorem twice (hn : ∀ i, 2 ≤ n i) (hh : 2 ≤ T.card) :
    2*(∑ i ∈ T, (n i-1)) ≤ ∏ i ∈ T, n i := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
  rw [← prod_erase_mul _ _ hi,← sum_erase_add _ _ hi]
  let x := ∑ j ∈ T.erase i, (n j-1)
  have ha := Replicate.at_least (T:=T.erase i) (n:=n)
    (fun j _ => by have := hn j;omega)
  have hx : 1 ≤ x := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (T.erase i).card by rw [card_erase_of_mem hi];omega)
    unfold x
    rw [← add_sum_erase _ _ hj]
    have := hn j
    omega
  apply le_trans _ (Nat.mul_le_mul_right (n i) ha)
  change 2*(x+(n i-1)) ≤ (x+1)*n i
  have he := hn i
  nlinarith [Nat.sub_add_cancel (show 1≤n i by omega)]

theorem plenty (ha : c ≤ a) (hb : b+2 ≤ a+c) (hc : 3 ≤ c)
    (h₀ : 13 ≤ c ∨ (2*c≤a ∧ 100≤c*a))
    (hu : a ≤ u) (hD : u^2 ≤ 2*D+(c-1)*u) (hv : 2*u ≤ D) :
    (a+b+c-2+u)^2*b ≤ D*(a*b*c) := by
  let P := a+b+c-2+u
  have hp : P ≤ 4*a+u := by unfold P; omega
  have hg : 100 ≤ c*a := by
    rcases h₀ with hh|hh
    · exact le_trans (by decide : 100 ≤ 13*13) (Nat.mul_le_mul hh (hh.trans ha))
    exact hh.2
  suffices P^2 ≤ D*(c*a) by
    have h := Nat.mul_le_mul_right b this
    rwa [show D*(c*a)*b=D*(a*b*c) by ring] at h
  by_cases ht : 2*c ≤ u
  · have h₂ : u^2 ≤ 4*D := by
      nlinarith only [hD,Nat.mul_le_mul_right u (show 2*(c-1) ≤ u by omega)]
    nlinarith only [Nat.pow_le_pow_left (show P ≤ 5*u by omega) 2,h₂,Nat.mul_le_mul_left D hg]
  have hx : 13 ≤ c := by omega
  have h₁ := Nat.mul_le_mul_left a hu
  have h₂ := Nat.mul_le_mul_left u (show u ≤ 2*a by omega)
  have h₃ := Nat.mul_le_mul hv (Nat.mul_le_mul_right a hx)
  nlinarith only [h₁,h₂,h₃,Nat.pow_le_pow_left hp 2]

theorem over (hn : ∀ i, 2 ≤ n i) (hT : (∑ i ∈ T, (n i-1))=u)
    (hm : ∀ i ∈ T, n i ≤ c) (ha : c ≤ a) (hb : b+2 ≤ a+c) (hc : 3 ≤ c)
    (h₀ : 13 ≤ c ∨ (2*c≤a ∧ 100≤c*a)) (hu : a ≤ u) :
    (a+b+c-2+u)^2*b ≤ (∏ i ∈ T, n i)*(a*b*c) := by
  have hh : 2 ≤ T.card := by
    by_contra! hx
    rcases (show T.card=0 ∨ T.card=1 by omega) with h|h
    · rw [card_eq_zero.mp h,sum_empty] at hT;omega
    obtain ⟨i,rfl⟩ := card_eq_one.mp h
    have := hm i (mem_singleton_self _)
    rw [sum_singleton] at hT
    omega
  rw [← hT]
  exact plenty ha hb hc h₀ (hT.symm ▸ hu) (Twin.pair_estimate
    (fun i _ => hn i) (fun j hj => by have := hm j hj;omega)) (twice hn hh)

end RankCompetition.TR05.Jet.Triangle.Lift
