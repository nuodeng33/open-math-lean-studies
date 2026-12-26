module

public import OriginalBlocks.Sorted

@[expose] public section
namespace MultiplicationBudget.OriginalBlocks
open Finset OriginalOuter
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B]

/-- The actual atom from q uniform A samples and a real-weighted independent
remainder y, expanded into a finite tuple sum with constant uniform factor. -/
lemma uniform_atom_expand (v : B → ℝ) (x : A → ℤ) (y : B → ℤ) (q : ℕ) (a : ℤ) :
    atom (prodWeight (WeightedSinc.sampleWeight (fun _ : A => 1/(Fintype.card A:ℝ)) q) v)
      (fun z : (Fin q → A) × B => DiscreteFourier.samples x q z.1+y z.2) a =
      (∑ p : Fin q → A, ∑ b, if DiscreteFourier.samples x q p+y b = a then v b else 0)/
        (Fintype.card A:ℝ)^q := by
  unfold atom prodWeight WeightedSinc.sampleWeight
  rw [Fintype.sum_prod_type]
  simp only [prod_const,card_univ,Fintype.card_fin,div_pow,one_pow]
  rw [sum_div]
  apply sum_congr rfl
  intro p hp
  rw [sum_div]
  apply sum_congr rfl
  intro b hb
  split <;> simp [div_eq_mul_inv,mul_comm]

/-- Outer atom bounded by expectation over exactly exposed minimum block.
Unlike a union bound over q choices, the conditioned block factor is 1/a. -/
theorem atom_label_bound {m n : ℕ} (lab : A → Fin m) (x : A → ℤ)
    (v : B → ℝ) (y : B → ℤ) (M p : Fin m → ℝ) (a : ℝ) (z : ℤ)
    (hA : 0 < (Fintype.card A:ℝ)) (ha : 0 < a)
    (hc : ∀ i, a ≤ (Fintype.card (fiber lab i):ℝ))
    (hinj : Function.Injective x)
    (hx : ∀ i (u : fiber lab i), 0 ≤ (x u.1:ℝ) ∧ (x u.1:ℝ) ≤ M i)
    (hv : ∀ b, 0 ≤ v b)
    (hp : ∀ i, 0 ≤ p i)
    (cap : ∀ i c, WeightedSinc.intervalMass v y c (M i) ≤ p i) :
    atom (prodWeight (WeightedSinc.sampleWeight (fun _ : A => 1/(Fintype.card A:ℝ)) (n+1)) v)
      (fun u : (Fin (n+1) → A) × B => DiscreteFourier.samples x (n+1) u.1+y u.2) z ≤
      (1/a)*(∑ l : Fin (n+1) → Fin m, labelWeight (blockMass lab) l*p (minLabel l)) := by
  classical
  rw [uniform_atom_expand,exposed_sum lab (n+1),sum_div,mul_sum]
  apply sum_le_sum
  intro l hl
  obtain ⟨k,hk⟩ := minLabel_hit l
  let F : Fin (n+1) → Type := fun j => fiber lab (l j)
  let x' : ∀ j, F j → ℤ := fun j u => x u.1
  have hcards : ∀ i, 0 < (Fintype.card (F i):ℝ) := fun i => ha.trans_le (hc (l i))
  have inj' : Function.Injective (x' k) := fun i j h => Subtype.ext (hinj h)
  have hx' : ∀ i, 0 ≤ (x' k i:ℝ) ∧ (x' k i:ℝ) ≤ M (l k) := hx (l k)
  have hcond := conditioned_average F x' v y k z (M (l k)) (p (l k)) hcards inj' hx' hv (cap (l k))
  let N : ℝ := Fintype.card (∀ i, F i)
  have hN : 0 < N := by
    dsimp [N]
    rw [Fintype.card_pi,Nat.cast_prod]
    exact prod_pos fun i _ => hcards i
  let D : ℝ := (Fintype.card A:ℝ)^(n+1)
  have hD : 0 < D := by dsimp [D]; positivity
  let X : ℝ := ∑ f : ∀ i, F i, ∑ b, if (∑ i, x' i (f i))+y b = z then v b else 0
  have hmass : N/D = labelWeight (blockMass lab) l := exposed_mass lab (n+1) l
  have hcond' : X/N ≤ p (l k)/a := hcond.trans
    (div_le_div_of_nonneg_left (hp (l k)) ha (hc (l k)))
  change X/D ≤ (1/a)*(labelWeight (blockMass lab) l*p (minLabel l))
  calc
    _ = (N/D)*(X/N) := by field_simp [hN.ne',hD.ne']
    _ ≤ (N/D)*(p (l k)/a) := mul_le_mul_of_nonneg_left hcond' (div_nonneg hN.le hD.le)
    _ = _ := by rw [hmass,hk]; ring

end
end MultiplicationBudget.OriginalBlocks
