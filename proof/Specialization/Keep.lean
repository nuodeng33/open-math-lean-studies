module

public import Specialization.LeadingRow

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule

variable {K : Type} [Field K] [CharZero K] {O B : ValuationSubring K} {V : Space K}
  {D : Finset ℕ} {v : ℕ → K[X]} {i j : ℕ} {p q : K[X]} {a : K} {S T : Directions K}

def Above (O : ValuationSubring K) (S : Directions K) (B : ValuationSubring K) :=
  Extension (baseRing O S) (nullIdeal O S) B

def Still (S : Directions K) (p : K[X]) := ∀ d ∈ S, vary d p = 0

def StableRows (S : Directions K) (D : Finset ℕ) (v : ℕ → K[X]) :=
  ∀ i ∈ D, Still S (v i)

lemma Still.weaken (h : Still S p) (le : T ≤ S) : Still T p :=
  fun d hd => h d (le hd)

lemma Still.coeff (h : Still S p) (i : ℕ) : Fixed S (p.coeff i) := by
  intro d hd
  rw [←coeff_vary,h d hd,coeff_zero]

lemma Still.sub (hp : Still S p) (hq : Still S q) : Still S (p-q) := by
  intro d hd
  ext i
  rw [coeff_vary,coeff_sub,map_sub,hp.coeff _ _ hd,hq.coeff _ _ hd,sub_zero,coeff_zero]

lemma Still.scale (hp : Still S p) (ha : Fixed S a) : Still S (a • p) := by
  intro d hd
  rw [vary_smul,hp _ hd,ha _ hd,smul_zero,zero_smul,zero_add]

lemma Still.normal (hp : Still S p) (i : ℕ) : Still S (normalize p i) := by
  refine hp.scale ?_
  intro d hd
  rw [d.leibniz_inv,hp.coeff _ _ hd,smul_zero]

lemma Above.into (h : Above O S B) (fixed : Fixed S a) (ha : a ∈ O) : a ∈ B :=
  h.base ⟨ha,fixed⟩

lemma Above.zero (h : Above O S B) (fixed : Fixed S a) (ha : a ∈ O.nonunits) :
    a ∈ B.nonunits :=
  h.vanish ⟨a,ValuationSubring.nonunits_subset ha,fixed⟩ ha

lemma Above.table (h : Above O S B) (tab : Table O V D v) (stable : StableRows S D v) :
    Table B V D v :=
  ⟨tab.finite,tab.dim,tab.inside,tab.row,
    fun i hi j => h.into ((stable i hi).coeff j) (tab.integral _ hi _),
    fun i hi j lt => h.zero ((stable i hi).coeff j) (tab.smaller _ hi _ lt)⟩

lemma Above.leading {ι : Type} [LinearOrder ι] {x : ι → K} {j : ι}
    (h : Above O S B) (fixed : ∀ i, Fixed S (x i)) (lead : Leading O x j) :
    Leading B x j := by
  have ratio (i : ι) : Fixed S (x i/x j) := by
    intro d hd
    rw [div_eq_mul_inv,d.leibniz,d.leibniz_inv,fixed _ d hd,fixed _ d hd,smul_zero,
      smul_zero,smul_zero,zero_add]
  exact ⟨lead.nz,fun i => h.into (ratio i) (lead.integral _),
    fun i lt => h.zero (ratio i) (lead.small _ lt)⟩

lemma StableRows.weaken (h : StableRows S D v) (le : T ≤ S) : StableRows T D v :=
  fun i hi => (h i hi).weaken le

end
end MultiplicationBudget.Specialization
