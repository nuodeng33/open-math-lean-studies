import CrestProper
import CrestUpper

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {p q h n : ℕ}

def bench (p q n : ℕ) (c : ℤ[X]) :=
  powers (p : ℤ[X]) (X^q+1+(p:ℤ[X])*c) n

theorem benchmark (hp : p.Prime) (ho : Odd p) (hn : 0 < n) (hq : 0 < q)
    (hh : h = q * p^n) (c : ℤ[X]) :
    coefficients (relations (bench p q n c) (law h)) = stair p q := by
  have he : stair p q = pair (p:ℤ[X]) (X^q+1+(p:ℤ[X])*c) := (rotate _ _ _).symm
  rw [he,bench]
  apply two_generated (prime_int hp) (does_not_divide hp hq c) hn
  rw [←he,hh]
  exact sign_depth ho _ _

theorem benchmark_read (hp : p.Prime) (ho : Odd p) (hn : 0 < n) (hq : 0 < q)
    (hh : h = q * p^n) (c : ℤ[X]) {v : Option (Fin (n+1)) → ℤ[X]}
    (hv : v ∈ relations (opposite (bench p q n c)) (law h)) :
    v ∈ localRows (relations (opposite (bench p q n c)) (law h)) (n+1)
      ↔ v none ∈ stair p q := by
  rw [opposite_space] at hv ⊢
  rw [←benchmark hp ho hn hq hh c]
  simpa only [proper,Fintype.card_fin] using exact_test hv

theorem signed_lower (hp : p.Prime) (ho : Odd p) (hn : 0 < n) (hq : 0 < q)
    (hh : h = q * p^n) (c : ℤ[X]) :
    let K := relations (opposite (bench p q n c)) (law h)
    row _ 1 ∈ K ∧ row _ 1 ∉ localRows K (n+1) := by
  have hv : row _ 1 ∈ relations (opposite (bench p q n c)) (law h) := by
    rw [opposite_space]
    exact constant_row _ _
  exact ⟨hv,fun h => proper_stair hp hq ((benchmark_read hp ho hn hq hh c hv).mp h)⟩

theorem small_lower (hh : 0 < h) :
    let K := relations (opposite (fun _ : Fin 1 => (1:ℤ[X]))) (law h)
    row _ 1 ∈ K ∧ row _ 1 ∉ localRows K 1 := by
  intro K
  have ht : row _ 1 ∈ K := by
    unfold K
    rw [opposite_space]
    exact constant_row _ _
  refine ⟨ht,fun he => ?_⟩
  unfold K at he ht
  rw [opposite_space] at he ht
  have he' : (1:ℤ[X]) ∈ coefficients (relations (fun _ : Fin 1 => (1:ℤ[X])) (law h)) :=
    (exact_test ht).mp he
  have hl : coefficients (relations (fun _ : Fin 1 => (1:ℤ[X])) (law h)) ≤ law h := by
    apply min_ideal.mpr
    intro v hv i
    change read _ v ∈ law h at hv
    simpa [read,Subsingleton.elim i 0] using hv
  have hd : (X^h + 1 : ℤ[X]) ∣ 1 := Ideal.mem_span_singleton.mp (hl he')
  have hz := natDegree_le_of_dvd hd one_ne_zero
  have hh' : natDegree (X^h + 1 : ℤ[X]) = h := by simp
  rw [hh',natDegree_one] at hz
  omega

end
end LocalArity
