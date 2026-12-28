module

public import TaperedConstruction.Build

@[expose] public section

namespace MultiplicationBudget.TaperedConstruction
open Polynomial
noncomputable section

variable {ι : Type*} {V W : Bank ι} {r s : ℕ} {p q : Formal ι}

structure Usable (V : Bank ι) (r : ℕ) (p : Formal ι) : Prop where
  mem : p ∈ V
  degree : p.natDegree ≤ r

theorem Usable.weaken (hp : Usable V r p) (h : r ≤ s) : Usable V s p :=
  ⟨hp.mem,hp.degree.trans h⟩

theorem Usable.transport (hp : Usable V r p) (h : V ≤ W) : Usable W r p :=
  ⟨h hp.mem,hp.degree⟩

theorem Usable.add (hp : Usable V r p) (hq : Usable V r q) : Usable V r (p+q) :=
  ⟨V.add_mem hp.mem hq.mem,(natDegree_add_le _ _).trans (max_le hp.degree hq.degree)⟩

theorem Usable.sub (hp : Usable V r p) (hq : Usable V r q) : Usable V r (p-q) :=
  ⟨V.sub_mem hp.mem hq.mem,(natDegree_sub_le _ _).trans (max_le hp.degree hq.degree)⟩

theorem Usable.smul (hp : Usable V r p) (c : Weights ι) : Usable V r (c • p) :=
  ⟨V.smul_mem _ hp.mem,(natDegree_smul_le _ _).trans hp.degree⟩

theorem Usable.zero : Usable V r 0 := ⟨V.zero_mem, by simp⟩

theorem Usable.sum {κ : Type*} {u : Finset κ} {f : κ → Formal ι}
    (h : ∀ j ∈ u, Usable V r (f j)) : Usable V r (∑ j ∈ u, f j) :=
  ⟨V.sum_mem (fun j hj => (h j hj).mem),
   natDegree_sum_le_of_forall_le _ _ (fun j hj => (h j hj).degree)⟩

def available (V : Bank ι) (r : ℕ) : Space ℝ where
  carrier := {f | ∃ p, Usable V r p ∧ origin p = f}
  zero_mem' := ⟨0,.zero,origin_zero⟩
  add_mem' := by
    rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact ⟨_,hp.add hq,origin_add _ _⟩
  smul_mem' := by
    rintro c _ ⟨p,hp,rfl⟩
    exact ⟨_,hp.smul (MvPolynomial.C c),by simp⟩

theorem available_mono (h : V ≤ W) (hc : r ≤ s) : available V r ≤ available W s := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨_,(hp.transport h).weaken hc,rfl⟩

theorem Usable.available_fixed {f : ℝ[X]} (h : Usable V r (fixed f)) : f ∈ available V r :=
  ⟨_,h,origin_fixed _⟩

theorem Usable.belongs (h : Usable V r p) : origin p ∈ available V r := ⟨_,h,rfl⟩

/-- A control can carry every requested tangent independently without changing
the base value, even if the source register already depends on controls. -/
theorem inject [Fintype ι] (f : ι → ℝ[X]) (h : ∀ j, f j ∈ available V r) :
    ∃ P, Usable V r P ∧ origin P = 0 ∧ ∀ i, variation i P = f i := by
  classical
  have lift (j : ι) : ∃ P, Usable V r P ∧ origin P = f j := h j
  choose P hp he using lift
  refine ⟨∑ j : ι, knob j • P j,Usable.sum (fun j _ => (hp j).smul _),?_,fun i => ?_⟩
  · simp [knob]
  simp [he]

end
end MultiplicationBudget.TaperedConstruction
