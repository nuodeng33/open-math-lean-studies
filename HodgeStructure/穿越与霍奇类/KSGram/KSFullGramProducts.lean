import KSFullGramQuartet

namespace KSGram
open KSFull KSClifford
open scoped Matrix
noncomputable section

def positive (p : M ℝ → Prop) : Set Fourth :=
  {T | ∃ (I : Type) (_inst : Fintype I) (F : I → M ℝ) (c : I → ℝ),
       (∀ i, p (F i)) ∧ (∀ i, 0 ≤ c i) ∧ T = ∑ i, c i • sq4 (F i)}

def squaresSpan (p : M ℝ → Prop) :=
  Submodule.span ℝ {T | ∃ X, p X ∧ T = sq4 X}

def product (X Y : M ℝ) : Fourth := sq4 (X+Y) - sq4 X - sq4 Y
def products (p : M ℝ → Prop) :=
  Submodule.span ℝ {T | ∃ X Y, p X ∧ p Y ∧ T = product X Y}

variable {p : M ℝ → Prop}

theorem sumInto {I : Type*} [Fintype I] {F : I → M ℝ} (pf : ∀ i, p (F i)) (c : I → ℝ) :
    ∑ i, c i • sq4 (F i) ∈ squaresSpan p := by
  apply Submodule.sum_mem
  exact fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,pf i,rfl⟩)

theorem positivesInto : positive p ⊆ squaresSpan p := by
  rintro T ⟨I,inst,F,c,h,_,rfl⟩
  exact sumInto h _

theorem productsEq (h : ∀ X Y, p X → p Y → p (X+Y)) : products p = squaresSpan p := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨X,Y,a,b,rfl⟩
    have i : ∀ Z, p Z → sq4 Z ∈ squaresSpan p := fun _ k => Submodule.subset_span ⟨_,k,rfl⟩
    exact Submodule.sub_mem _ (Submodule.sub_mem _ (i _ (h _ _ a b)) (i _ a)) (i _ b)
  apply Submodule.span_le.mpr
  rintro _ ⟨X,a,rfl⟩
  have r : product X X ∈ products p := Submodule.subset_span ⟨X,X,a,a,rfl⟩
  have k : sq4 X = (1/2:ℝ) • product X X := by
    rw [product,←two_smul ℝ,qScale]
    module
  rw [k]
  exact Submodule.smul_mem _ _ r

theorem fixedAdd (U : Submodule ℝ V6) (X Y : M ℝ) (x : fixed U X) (y : fixed U Y) :
    fixed U (X+Y) := by
  refine ⟨by rw [Matrix.transpose_add,x.1,y.1,neg_add],?_⟩
  intro u v p q a b e
  have h := x.2 u v p q a b e
  have k := y.2 u v p q a b e
  rw [System.D₂] at h k ⊢
  rw [mul_add,add_mul,←add_assoc,add_right_comm _ (_*Y),h,zero_add,k]

theorem overAdd (U : Submodule ℝ V6) (X Y : M ℝ) (x : over U X) (y : over U Y) :
    over U (X+Y) := by
  refine ⟨by rw [Matrix.transpose_add,x.1,y.1,neg_add],?_⟩
  intro u v a b e
  have h := x.2 u v a b e
  have k := y.2 u v a b e
  rw [System.D₂] at h k ⊢
  rw [mul_add,add_mul,←add_assoc,add_right_comm _ (_*Y),h,zero_add,k]

end
end KSGram
