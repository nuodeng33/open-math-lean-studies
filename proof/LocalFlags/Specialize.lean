module

public import LocalFlags.Data

@[expose] public section
namespace MultiplicationBudget.LocalFlags
open CutRanks Variations Specialization ProjectiveSections Submodule Polynomial
noncomputable section

open IsLocalRing BudgetAsymptotics.Circuit

variable {K : Type} [Field K] {O B : ValuationSubring K}
  {V W : Space K} {D : Finset ℕ} {a b : D} {z : ℕ} {u v : ℕ → K[X]} {p q : K[X]}

def normalized (h : Table B V D v) (hp : p ∈ V)
    (a₀ : Leading B (coordinates D p) a) :=
  reducePoly (h.normalized hp a₀).integral

lemma normalized_read (h : Table B V D v) (hp : p ∈ V)
    (a₀ : Leading B (coordinates D p) a) :
    coordinates D (normalized h hp a₀) = reduction a₀ := by
  funext i
  rw [coordinates,normalized,coeff_reduce,reduction]
  exact red_eq_of_eq _ _ (coeff_normalize ..)

lemma normalized_unit (h : Table B V D v) (hp : p ∈ V)
    (a₀ : Leading B (coordinates D p) a) :
    (normalized h hp a₀).coeff a.val = 1 :=
  (congrFun (normalized_read h hp a₀) a).trans (reduction_one a₀)

variable [CharZero K] [CharZero (ResidueField B)] {S : Directions K}

lemma specializes (e : Above O S B) (h : Table O V D v) (stable : StableRows S D v)
    (hp : p ∈ V) (hq : q ∈ V) (le : V ≤ W) (hit : p*q ∈ W)
    (a₀ : Leading B (coordinates D p) a) (b₀ : Leading B (coordinates D q) b)
    (next : Table B W (insert z D) u) :
    let t := e.table h stable
    Data (relative e) (rows t) a b z (normalized t hp a₀) (normalized t hq b₀) := by
  let t := e.table h stable
  have f := t.normalized hp a₀
  have g := t.normalized hq b₀
  refine ⟨rows_low t,?_,old_fits t f.integral (V.smul_mem _ hp),
    old_fits t g.integral (V.smul_mem _ hq),?_,(degree_reduce f).1,
    (degree_reduce g).1,normalized_unit t hp a₀,normalized_unit t hq b₀⟩
  · intro d hd i j
    exact red_fixed (h.integral _ i.property j) ((stable _ i.property).coeff j) e d hd
  intro j lt
  have lifted : normalize p a.val * normalize q b.val ∈ W := by
    rw [Specialization.normalize,Specialization.normalize,smul_mul_assoc,mul_smul_comm]
    exact W.smul_mem _ (W.smul_mem _ hit)
  change Fits D (rows t) (reducePoly f.integral * reducePoly g.integral) j
  rw [←mul_reduce]
  exact high_fits t next le (f.integral.mul g.integral) lifted _ lt

end
end MultiplicationBudget.LocalFlags
