module

public import Histories.Main

/-! All allowable positions for one extra multiplication in a five-doubling program. -/

@[expose] public section

namespace MultiplicationBudget.Histories.Index
open Polynomial MultiplicationBudget.Normal Symbolic
noncomputable section

variable {j a b : ℕ} {h : History} {p : Poly} {V : State}

/-- Zero is the natural degree of every constant, including zero itself. -/
def Available (j d : ℕ) := d=0 ∨ ∃ i ≤ j, d=2^i

structure Fits (j a b : ℕ) : Prop where
  pos : j ≤ 5
  ord : a ≤ b
  left : Available j a
  right : Available j b

/-- Canonical insertions only. A growing insertion before the end is
already strict or is a duplicate of the immediately following gate. -/
structure Extra (j a b : ℕ) : Prop extends Fits j a b where
  low : a+b ≤ 2^j ∨ j=5

theorem available_of_mem (pre : Walk (inputs ℝ) (doubles 1 j) V) (hp : p ∈ V) :
    Available j p.natDegree := by
  rcases Nat.eq_zero_or_pos p.natDegree with he|hp'
  · exact .inl he
  exact .inr (doubled_degrees pre hp hp')

theorem fits_of_run (hj : j≤5) (pr : Reaches (inputs ℝ) (delayed j a b) p) :
    Fits j a b := by
  obtain ⟨_,run,_⟩ := pr
  obtain ⟨_,left,right⟩ := walk_append_iff.mp run
  obtain ⟨_,hf,_,hg,rfl,rfl,ord,_⟩ := walk_cons_iff.mp right
  exact ⟨hj,ord,available_of_mem left hf,available_of_mem left hg⟩

def atom (d : ℕ) (c : ℝ) : Poly := if d = 0 then C c else X^d

theorem atom_degree (d : ℕ) (c : ℝ) : (atom d c).natDegree = d := by
  by_cases hd : d=0
  · rw [atom,ite_eq_left hd,natDegree_C,hd]
  rw [atom,ite_eq_right hd,natDegree_X_pow]

lemma atom_mem (left : Walk (inputs ℝ) (doubles 1 j) V)
    (powers : ∀ i ≤ j, (X^(2^i) : Poly) ∈ V) (ha : Available j a) (c : ℝ) :
    atom a c ∈ V := by
  unfold atom
  split
  next =>
    have one : (1:Poly)∈inputs ℝ := Submodule.subset_span (by simp)
    simpa [smul_eq_C_mul] using V.smul_mem c (left.le one)
  next hn =>
    obtain ⟨i,hi,rfl⟩ := ha.resolve_left hn
    exact powers i hi

lemma state_append (V : State) (l r : Program) :
    finalState V (l ++ r) = finalState (finalState V l) r := by
  induction l generalizing V with
  | nil => rfl
  | cons pair l ih =>
    rcases pair with ⟨f,g⟩
    exact ih _

lemma legal_append {l r : Program} (hl : Legal V l) (hr : Legal (finalState V l) r) :
    Legal V (l ++ r) := by
  induction l generalizing V with
  | nil => exact hr
  | cons pair l ih =>
    rcases pair with ⟨f,g⟩
    exact ⟨hl.1,hl.2.1,ih hl.2.2 hr⟩

/-- The inserted operands are the named monomials at positive degree and
arbitrary constants at zero degree. The resulting list reads X^32 even
if either or both constants are zero, or the new degree exceeds 32. -/
theorem Fits.realize (ok : Fits j a b) (c d : ℝ) :
    ∃ l r : Program, history l = doubles 1 j ∧ history r = doubles (2^j) (5-j) ∧
      history (l ++ (atom a c,atom b d)::r) = delayed j a b ∧
      Evaluates (l ++ (atom a c,atom b d)::r) (X^32) := by
  have hx : (X^1 : Poly) ∈ inputs ℝ := Submodule.subset_span (by simp)
  obtain ⟨U,left,powers⟩ := powers_preserved hx j
  simp only [mul_one] at powers
  have hf := atom_mem left powers ok.left c
  have hg := atom_mem left powers ok.right d
  let W := extend U (atom a c*atom b d)
  have hu : (X^(2^j) : Poly) ∈ W := Submodule.mem_sup_left (powers j le_rfl)
  obtain ⟨Z,right,out⟩ := powers_preserved hu (5-j)
  have he : 2^(5-j)*2^j = (32:ℕ) := Nat.pow_sub_mul_pow 2 ok.pos
  have hp := out _ le_rfl
  rw [he] at hp
  obtain ⟨l,hl,cl,sl⟩ := left.program
  obtain ⟨r,hr,cr,sr⟩ := right.program
  refine ⟨l,r,hl,hr,?_,legal_append cl ?_,?_⟩
  · change history (l ++ _) = doubles 1 j ++ (a,b)::doubles (2^j) (5-j)
    simp only [history,List.map_append,List.map_cons,atom_degree,min_eq_left ok.ord,max_eq_right ok.ord]
    rw [← hl,← hr]
    rfl
  · rw [sl]
    exact ⟨hf,hg,cr⟩
  rw [state_append,sl,finalState]
  exact sr.symm ▸ hp

theorem Fits.witness (ok : Fits j a b) : Tagged (delayed j a b) (X^32) := by
  obtain ⟨l,r,_,_,eq,leg⟩ := ok.realize 0 0
  exact tagged_iff.mpr ⟨_,eq,leg,natDegree_X_pow _⟩

theorem insertion_iff (hj : j≤5) :
    (∃ p, Tagged (delayed j a b) p) ↔ Fits j a b := by
  constructor
  · rintro ⟨_,hp⟩
    exact fits_of_run hj hp.1
  · exact fun ok => ⟨_,ok.witness⟩

end
end MultiplicationBudget.Histories.Index
