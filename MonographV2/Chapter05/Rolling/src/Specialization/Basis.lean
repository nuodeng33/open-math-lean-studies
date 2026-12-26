module

public import Specialization.Residue

@[expose] public section
namespace MultiplicationBudget.Specialization
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule

variable {K : Type} [Field K] {O : ValuationSubring K} {V : Space K} {D : Finset ℕ}
  {v : ℕ → K[X]} {i j : ℕ} {p : K[X]}

/-- Exact coordinates at pivot rows, with pivot degrees measured after
reduction in the residue field of O. -/
structure Table (O : ValuationSubring K) (V : Space K) (D : Finset ℕ) (v : ℕ → K[X]) :
    Prop where
  finite : FiniteDimensional K V
  dim : finrank K V = D.card
  inside : ∀ i ∈ D, v i ∈ V
  row : ∀ i ∈ D, ∀ j ∈ D, (v i).coeff j = if i = j then 1 else 0
  integral : ∀ i ∈ D, IntegralCoeffs O (v i)
  smaller : ∀ i ∈ D, VanishAbove O (v i) i

def read (V : Space K) (D : Finset ℕ) : V →ₗ[K] D → K where
  toFun p j := p.val.coeff j.val
  map_add' x y := by ext i; exact coeff_add _ _ _
  map_smul' a x := by
    ext i
    change (a • x.val).coeff _ = a * x.val.coeff _
    rw [smul_eq_C_mul,coeff_C_mul]

def assemble (D : Finset ℕ) (v : ℕ → K[X]) (x : ℕ → K) :=
  ∑ i ∈ D, x i • v i

lemma Table.assembled (h : Table O V D v) (x : ℕ → K) :
    assemble D v x ∈ V := V.sum_mem fun i hi => V.smul_mem _ (h.inside i hi)

lemma Table.readback (h : Table O V D v) (x : ℕ → K) (hj : j ∈ D) :
    (assemble D v x).coeff j = x j := by
  rw [assemble,finsetSum_coeff,Finset.sum_eq_single_of_mem j hj]
  · rw [smul_eq_C_mul,coeff_C_mul,h.row _ hj _ hj,ite_eq_left rfl,mul_one]
  intro i hi ne
  rw [smul_eq_C_mul,coeff_C_mul,h.row _ hi _ hj,ite_eq_right ne,mul_zero]

lemma Table.injective (h : Table O V D v) : Function.Injective (read V D) := by
  have := h.finite
  have eq : finrank K V = finrank K (D → K) := by rw [h.dim,Module.finrank_pi,Fintype.card_coe]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr
  intro y
  let x := fun i => if hi : i ∈ D then y ⟨i,hi⟩ else 0
  refine ⟨⟨_,h.assembled x⟩,?_⟩
  ext j
  exact (h.readback x j.property).trans (dite_eq_left j.property)

lemma Table.recover (h : Table O V D v) (hp : p ∈ V) :
    assemble D v p.coeff = p := by
  suffices (⟨_,h.assembled p.coeff⟩:V) = ⟨p,hp⟩ from congrArg Subtype.val this
  exact h.injective (funext fun j => h.readback _ j.property)

lemma Table.known (h : Table O V D v) (hp : p ∈ V) (zero : ∀ j ∈ D, p.coeff j = 0) :
    p = 0 := by
  rw [←h.recover hp,assemble]
  exact Finset.sum_eq_zero fun j hj => by rw [zero _ hj,zero_smul]

end
end MultiplicationBudget.Specialization
