module

public import TensorFrontiers.TR19.Reduction.Signs
public import TensorFrontiers.TR19.Extension.Many

/-! Arrays over a prefix of arbitrary length, evaluated on tuples of vectors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q d : ℕ}

namespace Reduction


open Extension

abbrev shape (L : List ℕ) := prependMany L ![]

variable {n : Fin d → ℕ}

def coord (x : Inputs n) (i : Index n) := ∏ j, x j (i j)

section
variable {E : Type} [AddCommMonoid E] [Module ℝ E]

def value (n : Fin d → ℕ) (f : Index n → E) (x : Inputs n) : E :=
  ∑ i, coord x i • f i

def rows (a : ℕ) (n : Fin d → ℕ) (f : Index (prepend a n) → E)
    (i : Fin a) (j : Index n) := f (idx a n (i,j))

def mount (a : ℕ) (n : Fin d → ℕ) (f : Fin a → Index n → E)
    (j : Index (prepend a n)) :=
  f ((idx a n).symm j).1 ((idx a n).symm j).2

omit [AddCommMonoid E] [Module ℝ E] in
theorem rows_mount (f : Fin a → Index n → E) (i : Fin a) :
    rows a n (mount a n f) i = f i := by
  ext j
  simp [mount,rows]

def restrict (a : ℕ) (n : Fin d → ℕ) (f : Index (prepend a n) → E) (u : V a)
    (j : Index n) : E :=
  ∑ i, u i • rows a n f i j

theorem value_smul (f : Index n → E) (x : Inputs n) (s : ℝ) :
    value n (s • f) x = s • value n f x := by
  simp only [value,Pi.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem value_cons (f : Index (prepend a n) → E) (u : V a) (x : Inputs n) :
    value (prepend a n) f (args a n (u,x)) =
    ∑ i, u i • value n (rows a n f i) x := by
  unfold value
  rw [← (idx a n).sum_comp, Fintype.sum_prod_type]
  simp only [coord, Fin.prod_univ_succ, rows, Finset.smul_sum, smul_smul]
  rfl

theorem value_restrict (f : Index (prepend a n) → E) (u : V a) (x : Inputs n) :
    value n (restrict a n f u) x = value (prepend a n) f (args a n (u,x)) := by
  rw [value_cons]
  simp only [value,restrict,Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _

theorem value_nil (f : Index (shape []) → E) (x : Inputs (shape [])) :
    value (shape []) f x = f (fun i => Fin.elim0 i) := by
  let i : Index (shape []) := fun j => Fin.elim0 j
  have hh : ∀ j : Index (shape []), j = i := fun j => funext fun l => Fin.elim0 l
  rw [value, Finset.sum_eq_single i]
  · simp [coord, i]
  · exact fun j _ hj => (hj (hh j)).elim
  · exact fun h => (h (Finset.mem_univ i)).elim

end

theorem constant_dot (L : List ℕ) (f g : Index (shape L) → V k)
    (h : ∀ x, unitInputs (shape L) x → (value (shape L) f x ⬝ᵥ value (shape L) g x)^2 = 1)
    (x y : Inputs (shape L)) (hx : unitInputs (shape L) x) (hy : unitInputs (shape L) y) :
    value (shape L) f x ⬝ᵥ value (shape L) g x =
      value (shape L) f y ⬝ᵥ value (shape L) g y := by
  induction L with
  | nil => simp only [value_nil]
  | cons a L ih =>
    let n := shape L
    change Index (prepend a n) → V k at f g
    change Inputs (prepend a n) at x y
    change value (prepend a n) f x ⬝ᵥ value (prepend a n) g x =
      value (prepend a n) f y ⬝ᵥ value (prepend a n) g y
    obtain ⟨⟨u,x⟩,rfl⟩ := (args a n).surjective x
    obtain ⟨⟨v,y⟩,rfl⟩ := (args a n).surjective y
    obtain ⟨hu,hx⟩ := (unit_args a n _ _).mp hx
    obtain ⟨hv,hy⟩ := (unit_args a n _ _).mp hy
    let z (w : V a) (t : Inputs n) :=
      value (prepend a n) f (args a n (w,t)) ⬝ᵥ value (prepend a n) g (args a n (w,t))
    have hq : Quadratic (fun w => z w x) := by
      simp only [z,value_cons]
      exact q_pair (fun i => value n (rows a n f i) x) (fun i => value n (rows a n g i) x)
    have e : z u x = z v x :=
      hq.same (fun w hw => h _ ((unit_args a n _ _).mpr ⟨hw,hx⟩)) hu hv
    refine e.trans ?_
    have ht := ih (restrict a n f v) (restrict a n g v) (fun t ht => by
      erw [value_restrict,value_restrict]
      exact h _ ((unit_args a n _ _).mpr ⟨hv,ht⟩)) x y hx hy
    erw [value_restrict,value_restrict,value_restrict,value_restrict] at ht
    exact ht

end Reduction

end TensorFrontiers.TR19
