import CrownTune
import CrownFinal

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {p q n h : ℕ} {z : Fin (n+1) → ℤ[X]}

theorem perturb {ι : Type} [Fintype ι] {w z : ι → ℤ[X]} {I J : Ideal ℤ[X]}
    (hI : I ≤ J) (hw : ∀ i, z i - w i ∈ J) : relations z I ≤ relations w J := by
  intro v hv
  have hd : read z v - read w v ∈ J := by
    rw [read,read,←sum_sub_distrib]
    apply J.sum_mem
    exact fun i _ => by rw [←mul_sub]; exact J.mul_mem_left _ (hw i)
  change read w v ∈ J
  have hl : read z v ∈ J := hI hv
  simpa using J.sub_mem hl hd

theorem individual (hp : p.Prime) (ho : p ≠ 2) (hq : 0 < q)
    (he : h = q*p^n) (hz : tuned h n z) :
    coefficients (relations z (law h)) ≤ stair p q := by
  have hI : law h ≤ stair p q ^ (n+1) := by
    rw [he]
    exact sign_depth (hp.odd_of_ne_two ho) n q
  have hn : ¬ (p:ℤ[X]) ∣ X^q+1 := by simpa using does_not_divide hp hq 0
  have hg : coefficients (relations (powers (p:ℤ[X]) (X^q+1) n) (stair p q ^ (n+1))) ≤
      stair p q := powers_test (prime_int hp) hn le_rfl
  apply min_ideal.mpr
  exact fun v hv i => hg (entry ((perturb hI (hz p hp ho q he)) hv) i)

theorem all_at_once (hh : 0 < h) (hb : below h n) (hn : 0 < n)
    (hz : tuned h n z) {v : Option (Fin (n+1)) → ℤ[X]}
    (hv : v ∈ relations (opposite z) (law h)) :
    v ∈ localRows (relations (opposite z) (law h)) (n+1) ↔ commonTest h n (v none) := by
  rw [opposite_space] at hv ⊢
  have he : v ∈ localRows (shifted (relations z (law h))) (n+1) ↔
      v none ∈ coefficients (relations z (law h)) := by
    simpa only [proper,Fintype.card_fin] using exact_test hv
  rw [he]
  constructor
  · exact fun ha p hp ho q hq h => individual hp ho hq h hz ha
  · intro ha
    have ht := certify hh hb hn ha (opposite z)
    rw [opposite_space] at ht
    have ht' := ht _ (constant_row (relations z (law h)) 1)
    rw [show v none • row _ 1 = row (Fin (n+1)) (v none) by ext; simp [row]] at ht'
    have hp : row _ (v none) ∈ proper (relations z (law h)) := by
      simpa only [proper,Fintype.card_fin] using ht'
    exact (exact_test (constant_row _ _)).mp hp

end
end LocalArity
