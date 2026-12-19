module

public import QEFinish
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Logic.Equiv.List

@[expose] public section
noncomputable section
open Set MeasureTheory SignType
open scoped Classical RealInnerProductSpace
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial
namespace Dictionary.QE
variable {A I J : Type} {m n : ℕ}

/-- Enumerate rational-polynomial and rational-endpoint triples, allowing
    repetition. Only sign-tree tests, not a real root oracle, accept an output. -/
def fromList (a : List ℚ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range a.length, Polynomial.monomial i (a[i]?.getD 0)

def enumerate (j : ℕ) : Name :=
  let e := (Encodable.decode j : Option (List ℚ × ℚ × ℚ)).getD ([],0,0)
  ⟨fromList e.1,e.2.1,e.2.2⟩

lemma onto : Function.Surjective enumerate := by
  rintro ⟨p,l,u⟩
  let a := List.ofFn (fun i : Fin (p.natDegree+1) => p.coeff i)
  refine ⟨Encodable.encode (a,l,u),?_⟩
  simp only [enumerate,Encodable.encodek,Option.getD_some,Name.mk.injEq,and_self,and_true]
  unfold fromList a
  rw [List.length_ofFn]
  refine Eq.trans ?_ (Polynomial.as_sum_range p).symm
  apply Finset.sum_congr rfl
  intro i hi
  rw [List.getElem?_ofFn,dif_pos (Finset.mem_range.mp hi)]
  rfl

def found (t : SignTree Unit Bool) := ∃ j : ℕ, accepts t (enumerate j) = true

def output (t : SignTree Unit Bool) (h : found t) : Name :=
  enumerate (Nat.find h)

theorem exact_output [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (Y : A → R n) (ν : Measure A) [IsFiniteMeasure ν] (V : Dict (R n) m)
    {lam : ℝ} (ε δ : ℝ) (hl : 0 < lam) (c : Input A n m → Name)
    (hc : ∀ i, (c i).Names (pack Y ν V lam ε δ i)) :
    let t := bindData c (attained A n m)
    ∃ h : found t, ∀ U : Dict (R n) m, Optimal lam (ν.map Y) U →
      (output t h).Names (objective lam (ν.map Y) U) := by
  obtain ⟨W,hw,_,_,⟨d,hd⟩,hh⟩ := algebraic_minimum Y ν V ε δ hl c hc
  obtain ⟨j,hj⟩ := onto d
  let t := bindData c (attained A n m)
  have h : found t := ⟨j,by rw [hj]; exact hd⟩
  refine ⟨h,fun U hu => ?_⟩
  rw [le_antisymm (hu W) (hw U)]
  exact (hh _).mp (Nat.find_spec h)

#print axioms exact_output
end Dictionary.QE
