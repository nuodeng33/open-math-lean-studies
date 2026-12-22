module

public import Histories.Exclusion

/-! Ordered factor lists and the exact label map to sorted pairs. All intermediate polynomials are retained. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic
noncomputable section


abbrev Program := List (Poly × Poly)

/-- Only the two operands of one multiplication are exchanged.
The chronological order of the gates is unchanged. -/
def history (l : Program) : History := l.map fun t =>
  (min t.1.natDegree t.2.natDegree,max t.1.natDegree t.2.natDegree)

def finalState : State → Program → State
  | V, [] => V
  | V, (f,g)::l => finalState (extend V (f*g)) l

def Legal : State → Program → Prop
  | _, [] => True
  | V, (f,g)::l => f∈V ∧ g∈V ∧ Legal (extend V (f*g)) l

def Evaluates (l : Program) (p : Poly) : Prop :=
  Legal (inputs ℝ) l ∧ p ∈ finalState (inputs ℝ) l

def programImage (h : History) : Set Vec :=
  {v | ∃ l : Program, history l=h ∧ ∃ p, Evaluates l p ∧ p.natDegree=32 ∧ vector p=v}

variable {l : Program} {V W : State} {h : History} {p : Poly} {n : ℕ}

theorem history_length (l : Program) : (history l).length=l.length := List.length_map _

theorem Legal.walk (hl : Legal V l) : Walk V (history l) (finalState V l) := by
  induction l generalizing V with
  | nil => exact .nil V
  | cons t l ih =>
    rcases t with ⟨f,g⟩
    rw [Legal] at hl
    have tail := ih hl.2.2
    simp only [history,List.map_cons,finalState]
    rcases le_total f.natDegree g.natDegree with le|le
    · rw [min_eq_left le,max_eq_right le]
      exact .cons hl.1 hl.2.1 le tail
    · rw [min_eq_right le,max_eq_left le]
      have eq : extend V (g*f) = extend V (f*g) := by rw [mul_comm]
      exact .cons hl.2.1 hl.1 le (by rw [eq]; exact tail)

theorem Walk.program (run : Walk V h W) :
    ∃ l : Program, history l=h ∧ Legal V l ∧ finalState V l=W := by
  induction run with
  | nil => exact ⟨[],rfl,trivial,rfl⟩
  | @cons V W h f g hf hg ord _ ih =>
    obtain ⟨l,rfl,ok,fin⟩ := ih
    exact ⟨(f,g)::l,by simp [history,min_eq_left ord,max_eq_right ord],⟨hf,hg,ok⟩,fin⟩

theorem tagged_iff :
    Tagged h p ↔ ∃ l : Program, history l=h ∧ Evaluates l p ∧ p.natDegree=32 := by
  constructor
  · rintro ⟨⟨W,run,hp⟩,deg⟩
    obtain ⟨l,he,leg,rfl⟩ := run.program
    exact ⟨l,he,⟨leg,hp⟩,deg⟩
  · rintro ⟨l,rfl,⟨leg,hp⟩,deg⟩
    exact ⟨⟨_,leg.walk,hp⟩,deg⟩

theorem program_iff :
    Computes (inputs ℝ) n p ↔ ∃ l : Program, l.length=n ∧ Evaluates l p := by
  rw [computes_iff]
  constructor
  · rintro ⟨h,rfl,W,run,hp⟩
    obtain ⟨l,rfl,leg,rfl⟩ := run.program
    exact ⟨l,(history_length l).symm,leg,hp⟩
  · rintro ⟨l,rfl,leg,hp⟩
    exact ⟨_,history_length l,_,leg.walk,hp⟩

theorem programImage_eq (h : History) : programImage h = image h := by
  ext v
  constructor
  · rintro ⟨l,he,p,pr,deg,rfl⟩
    exact ⟨p,tagged_iff.mpr ⟨l,he,pr,deg⟩,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    obtain ⟨l,he,pr,deg⟩ := tagged_iff.mp hp
    exact ⟨l,he,p,pr,deg,rfl⟩

theorem program_classification (len : h.length ≤ 6) :
    ((interior (programImage h)).Nonempty ↔ h ∈ mainLabels) ∧
    ((interior (closure (programImage h))).Nonempty ↔ h ∈ mainLabels) := by
  rw [programImage_eq]
  exact history_classification len

theorem program_obstruction :
    ∃ q : MvPolynomial (Fin 33) ℝ, q ≠ 0 ∧
      ∀ l : Program, l.length ≤ 6 → history l ∉ mainLabels →
      ∀ p : Poly, Evaluates l p → p.natDegree=32 → MvPolynomial.eval (vector p) q = 0 := by
  obtain ⟨q,nz,van⟩ := labelled_obstruction
  refine ⟨q,nz,?_⟩
  intro l len skip p ev deg
  exact van _ ((history_length l).trans_le len) skip _
    (subset_closure ⟨p,tagged_iff.mpr ⟨l,rfl,ev,deg⟩,rfl⟩)

end
end MultiplicationBudget.Histories
