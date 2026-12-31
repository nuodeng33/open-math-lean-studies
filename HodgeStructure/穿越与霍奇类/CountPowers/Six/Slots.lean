import OddSigns

namespace SixRows

inductive Atom (V I : Type*) where
  | standard (v : V)
  | line (i : I) (positive : Bool)
  deriving DecidableEq

open Atom

variable {V I : Type*}

def flip : Atom V I → Atom V I
  | standard v => standard v
  | line i b => line i (!b)

theorem reversal (x : Atom V I) : flip (flip x) = x := by
  cases x <;> simp only [flip,Bool.not_not]

variable [DecidableEq V] [DecidableEq I]

def difference (u : Multiset (Atom V I)) (i : I) : ℤ :=
  u.count (line i true) - (u.count (line i false) : ℤ)

def good (u : Multiset (Atom V I)) : Prop :=
  (∀ v, Even (u.count (standard v))) ∧ ∀ i, difference u i = 0

theorem lineCount (a : Atom V I) (u : Multiset (Atom V I)) (j : I) :
    difference (a ::ₘ u) j = difference u j +
      (if line j true = a then 1 else 0) - (if line j false = a then 1 else 0) := by
  unfold difference
  rw [Multiset.count_cons,Multiset.count_cons]
  split <;> split <;> omega

variable {G : Type*} [Group G]

def measure (χ : I → Binary G) (g : G) : Atom V I → ℤ
  | standard _ => 0
  | line i true => (χ i).read g
  | line i false => -(χ i).read g

omit [DecidableEq V] [DecidableEq I] in
theorem flipMeasure (χ : I → Binary G) (g : G) (a : Atom V I) :
    measure χ g (flip a) = -measure χ g a := by
  cases a with
  | standard => simp [flip,measure]
  | line i b => cases b <;> simp [flip,measure]

variable [Fintype I]

theorem contribution (χ : I → Binary G) (g : G) (a : Atom V I) :
    ∑ i, ((if line i true = a then (1:ℤ) else 0) -
       (if line i false = a then (1:ℤ) else 0)) * (χ i).read g = measure χ g a := by
  cases a with
  | standard => simp [measure]
  | line j b =>
    cases b <;> simp [measure,ite_mul]

theorem readCounts (χ : I → Binary G) (g : G) (u : Multiset (Atom V I)) :
    ∑ i, difference u i * (χ i).read g = (u.map (measure χ g)).sum := by
  induction u using Multiset.induction_on with
  | empty => simp [difference]
  | cons a u ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons,← ih, lineCount,
      add_sub_assoc,add_mul, Finset.sum_add_distrib,contribution]
    rw [add_comm]

variable [Fintype G]

theorem goodOfTests {χ : I → Binary G} (hd : Distinct χ) {u : Multiset (Atom V I)}
    (he : ∀ v, Even (u.count (standard v)))
    (hm : ∀ g, (u.map (measure χ g)).sum = 0) : good u := by
  refine ⟨he,separate hd _ ?_⟩
  intro g
  rw [readCounts,hm]

end SixRows
