module

public import StructureCompetition.IsolatedGaps.Head

/-! Arbitrary leading drops and the two specific normalized prefixes. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def Head (l : Level) (Y : ℝ[X]) (z β g : ℝ) :=
  MonicBlock l.height Y ∧ Y.coeff (l.degree-2) = z ∧
    Y.coeff (l.degree-3) = β ∧ Y.coeff (l.degree-5) = g

def wide (l : Level) (u v z β g a b c : ℝ) : Prefix :=
  let k := (l.k:ℝ)
  let d := (z-k*u)/(k-1)
  let e := (β-k*v)/(k-1)
  ⟨d,e,u,v,a,u*v+(g-z*β+(k-1)*d*e)/k,b,c⟩

def slopeU (l : Level) (z a : ℝ) := (l.k:ℝ)*z+(l.k-1:ℝ)*(z^2+a)
def slopeD (l : Level) (z a : ℝ) := -((l.k:ℝ)+1)*z-l.k*(z^2+a)

def normal (l : Level) (z g a : ℝ) : Prefix :=
  let k := (l.k:ℝ)
  let u := slopeU l z a
  let d := slopeD l z a
  ⟨d,-1,u,1,0,u+(g-z-(k-1)*d)/k,0,0⟩

def zeroSlice (l : Level) (z g : ℝ) : Prefix :=
  ⟨z/(l.k-1:ℝ),0,0,0,0,g/(l.k:ℝ),0,0⟩

variable (l : Level)

lemma k_nonzero : (l.k:ℝ) ≠ 0 := (show (0:ℝ) < l.k from by exact_mod_cast l.k_pos).ne'

lemma k_sub_one_ne : (l.k:ℝ)-1 ≠ 0 := by cases l <;> norm_num [Level.k]

theorem head_rule (P : Prefix) (z β g : ℝ) :
    Head l (realProduct P l) z β g ↔
    (l.k:ℝ)*P.h6 + (l.k-1:ℝ)*P.d = z ∧
    (l.k:ℝ)*P.h5 + (l.k-1:ℝ)*P.e = β ∧
    (l.k:ℝ)*(P.h3-P.h6*P.h5) - (l.k-1:ℝ)*P.d*P.e = g-z*β := by
  rw [Head,and_iff_right (product_block P l),← read_log,actual_log]
  simp only [Prod.mk.injEq]

theorem wide_head (u v z β g a b c : ℝ) :
    Head l (realProduct (wide l u v z β g a b c) l) z β g := by
  rw [head_rule]
  have hx := k_nonzero l
  have hy := k_sub_one_ne l
  simp only [wide]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem normal_head (z g a : ℝ) :
    Head l (realProduct (normal l z g a) l) z 1 g := by
  rw [head_rule]
  have hx := k_nonzero l
  simp only [normal,slopeU,slopeD]
  refine ⟨?_,?_,?_⟩
  · ring
  · ring
  field_simp
  ring

theorem zero_head (z g : ℝ) : Head l (realProduct (zeroSlice l z g) l) z 0 g := by
  rw [head_rule]
  have hx := k_nonzero l
  have hy := k_sub_one_ne l
  simp only [zeroSlice]
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> ring

theorem arbitrary_drops (u v z β g a b c : ℝ) :
    ∃ P : Prefix, P.h6 = u ∧ P.h5 = v ∧ P.h4 = a ∧ P.h2 = b ∧ P.h1 = c ∧
      Head l (realProduct P l) z β g ∧
      Program initial l.budget (augment (old P l) (realProduct P l)) :=
  ⟨wide l u v z β g a b c,rfl,rfl,rfl,rfl,rfl,wide_head l _ _ _ _ _ _ _ _,unrestricted_program _ _⟩

end

end StructureCompetition.IsolatedGaps
