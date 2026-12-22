module

public import MatrixCertificates.Degree30Membership

/-! An interpreter for products of two free readouts, with untruncated coefficient arrays. -/
@[expose] public section

namespace MultiplicationBudget.RealDegrees
open Degree30 Polynomial

abbrev Form := List (ℕ × Option ℕ)
abbrev Word := List (Form × Form)

structure Program where
  word : Word
  output : Form

section
variable {A : Type*} [Zero A] [One A] [Add A] [Mul A]

/-- A missing weight means coefficient one. Registers are numbered newest first. -/
def combine (w : ℕ → A) (u : List (List A)) : Form → List A
  | [] => []
  | (k, a)::t =>
    let q := u[k]?.getD []
    let v := match a with
      | none => q
      | some i => pscale (w i) q
    padd v (combine w u t)

def run (w : ℕ → A) (out : Form) : Word → List (List A) → List A
  | [], u => combine w u out
  | (l,r)::t, u =>
    run w out t (pmul (combine w u l) (combine w u r) :: u)

def coeffs (c : Program) (w : ℕ → A) : List A :=
  run w c.output c.word [[0,1],[1]]

def values (c : Program) (w : ℕ → A) {n : ℕ} (i : Fin n) :=
  (coeffs c w)[i.val]?.getD 0

end

def Held (E : Space ℝ) (u : List (List ℝ)) : Prop :=
  ∀ v ∈ u, readPoly v ∈ E

theorem combine_mem {E : Space ℝ} {u : List (List ℝ)} (hu : Held E u)
    (w : ℕ → ℝ) (a : Form) : readPoly (combine w u a) ∈ E := by
  induction a with
  | nil => exact E.zero_mem
  | cons t a ih =>
    obtain ⟨k,j⟩ := t
    have h : readPoly (u[k]?.getD []) ∈ E := by
      cases he : u[k]? with
      | none => exact E.zero_mem
      | some p => exact hu p (List.mem_of_getElem? he)
    cases j
    · rw [combine,read_add]
      exact E.add_mem h ih
    · rw [combine,read_add,read_scale]
      exact E.add_mem (E.smul_mem _ h) ih

theorem run_computes (w : ℕ → ℝ) (out : Form) (t : Word)
    {E : Space ℝ} {u : List (List ℝ)} (hu : Held E u) :
    Computes E t.length (readPoly (run w out t u)) := by
  induction t generalizing E u with
  | nil => exact .finish (combine_mem hu w out)
  | cons a t ih =>
    obtain ⟨l,r⟩ := a
    rw [run,List.length_cons]
    apply Computes.gate (combine_mem hu w l) (combine_mem hu w r)
    apply ih
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · rw [read_mul]
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    · exact Submodule.mem_sup_left (hu _ hq)

theorem computes (c : Program) (w : ℕ → ℝ) :
    Computes (inputs ℝ) c.word.length (readPoly (coeffs c w)) := by
  apply run_computes
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl <;> apply Submodule.subset_span <;> simp [readPoly]

end MultiplicationBudget.RealDegrees
