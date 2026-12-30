import Std

/-!
The first nonzero term of a family of noncommuting moments.
The hypotheses edge and middle are the scalar consequences of (3)
in KummerInput/181. No commutation of the operators is assumed.
-/
namespace Jumping

universe u
structure System (L V R : Type u) where
  empty : V
  zero : R
  base : L → V
  act : L → V → V
  pair : V → V → R
  symm : ∀ a b, pair a b = pair b a
  adj : ∀ i a b, pair (act i a) b = pair a (act i b)
  edge : ∀ a, (∀ i, pair (base i) a = zero) → ∀ i j,
    pair a (act i (base j)) = pair a (act j (base i))
  middle : ∀ a b, (∀ i, pair (base i) a = zero) →
    (∀ i, pair (base i) b = zero) → ∀ i j,
    pair a (act i (act j b)) = pair a (act j (act i b))

variable {L V R : Type u} (D : System L V R)

def arm : List L → V
  | [] => D.empty
  | [i] => D.base i
  | i::j::p => D.act i (arm (j::p))

def term : List L → R
  | [] => D.zero
  | i::p => D.pair (D.base i) (arm D p)

theorem arm_cons (i : L) (p : List L) (hp : p ≠ []) :
    arm D (i::p) = D.act i (arm D p) := by
  cases p with
  | nil => contradiction
  | cons _ _ => rw [arm]

theorem cut (p q : List L) (hp : p ≠ []) (hq : q ≠ []) :
    term D (p.reverse ++ q) = D.pair (arm D p) (arm D q) := by
  induction p generalizing q with
  | nil => contradiction
  | cons i p ih =>
    by_cases h : p = []
    · subst p
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, term, arm]
    rw [List.reverse_cons, List.append_assoc]
    change term D (p.reverse ++ i::q) = _
    rw [ih _ h (List.cons_ne_nil _ _), arm_cons D i q hq, arm_cons D i p h, D.adj]

theorem cut' (p q : List L) (hp : p ≠ []) (hq : q ≠ []) :
    term D (p ++ q) = D.pair (arm D p.reverse) (arm D q) := by
  have e := cut D p.reverse q (by simpa) hq
  simpa only [List.reverse_reverse] using e

def Earlier (d : Nat) : Prop :=
  ∀ p : List L, 2 ≤ p.length → p.length < d → term D p = D.zero

theorem normal {d : Nat} (hz : Earlier D d) (p : List L) (hp : p ≠ [])
    (hs : p.length + 1 < d) (i : L) : D.pair (D.base i) (arm D p) = D.zero := by
  have ha : 0 < p.length := by cases p <;> simp_all
  exact hz (i::p) (by simp only [List.length_cons]; omega) hs

theorem adjacent {d : Nat} (hz : Earlier D d) (p q : List L) (i j : L)
    (hd : (p ++ i::j::q).length = d) :
    term D (p ++ i::j::q) = term D (p ++ j::i::q) := by
  simp only [List.length_append,List.length_cons] at hd
  by_cases hp : p = []
  · subst p
    by_cases hq : q = []
    · subst q
      simp only [List.nil_append, term, arm]
      exact D.symm _ _
    simp only [List.nil_append, term, arm_cons D i q hq, arm_cons D j q hq]
    rw [← D.adj, ← D.adj, D.symm _ (arm D q), D.symm (D.act _ _) (arm D q)]
    exact D.edge _ (normal D hz q hq (by omega)) _ _
  rw [cut' D p _ hp (List.cons_ne_nil _ _), cut' D p _ hp (List.cons_ne_nil _ _)]
  have l := normal D hz p.reverse (by simpa) (by rw [List.length_reverse]; omega)
  by_cases hq : q = []
  · subst q
    simp only [arm]
    exact D.edge _ l _ _
  rw [arm_cons D i _ (List.cons_ne_nil _ _),arm_cons D j _ (List.cons_ne_nil _ _),
    arm_cons D j q hq, arm_cons D i q hq]
  exact D.middle _ _ l (normal D hz q hq (by omega)) _ _

def Symmetric (d : Nat) : Prop :=
  ∀ p q : List L, p.length = d → p.Perm q → term D p = term D q

theorem symmetric {d : Nat} (hz : Earlier D d) : Symmetric D d := by
  have withPrefix : ∀ (p q : List L), p.Perm q → ∀ c : List L,
      (c ++ p).length = d → term D (c ++ p) = term D (c ++ q) := by
    intro p q h
    induction h with
    | nil => exact fun _ _ => rfl
    | cons i _ ih =>
      intro c hc
      have h' := ih (c ++ [i]) (by simpa only [List.append_assoc,
        List.cons_append,List.nil_append])
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h'
    | swap i j p =>
      intro c hc
      exact adjacent D hz c p j i hc
    | trans h₁ _ ih₁ ih₂ =>
      intro c hc
      exact (ih₁ c hc).trans (ih₂ c (by
        rw [List.length_append,← h₁.length_eq,← List.length_append,hc]))
  intro p q hp h
  simpa only [List.nil_append] using withPrefix p q h [] (by simpa)

/-- In characteristic zero, a symmetric multilinear form vanishing on
the diagonal vanishes identically. This is the polarization input. -/
def DiagonalZeroBelow (d : Nat) : Prop :=
  ∀ j : Nat, 2 ≤ j → j < d → Symmetric D j →
    ∀ p : List L, p.length = j → term D p = D.zero

theorem firstTerm (d : Nat) (h : DiagonalZeroBelow D d) :
    Earlier D d ∧ Symmetric D d := by
  suffices earlier : ∀ n : Nat, n ≤ d → Earlier D n from
    ⟨earlier d (Nat.le_refl d), symmetric D (earlier d (Nat.le_refl d))⟩
  intro n
  induction n with
  | zero => intro _ p _ hp; omega
  | succ n ih =>
    intro hn p hp hp'
    have h₀ := ih (by omega)
    by_cases hs : p.length < n
    · exact h₀ p hp hs
    exact h n (by omega) (by omega) (symmetric D h₀) p (by omega)

theorem lowerPair {d : Nat} (h : DiagonalZeroBelow D d) (p q : List L)
    (hp : p ≠ []) (hq : q ≠ []) (hd : p.length + q.length < d) :
    D.pair (arm D p) (arm D q) = D.zero := by
  rw [← cut D p q hp hq]
  have h₁ : 0 < p.length := by cases p <;> simp_all
  have h₂ : 0 < q.length := by cases q <;> simp_all
  apply (firstTerm D d h).1
  · rw [List.length_append, List.length_reverse]; omega
  · rw [List.length_append, List.length_reverse]; omega

#print axioms arm_cons
#print axioms cut
#print axioms cut'
#print axioms normal
#print axioms adjacent
#print axioms symmetric
#print axioms firstTerm
#print axioms lowerPair

end Jumping
