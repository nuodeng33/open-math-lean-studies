import WeightFields
import CutRanks.High
import Mathlib.Combinatorics.Additive.Energy

/-! Chapter 5, repeated differences at a specified cut.

The additive-energy and matching arguments below are the combinatorial
parts of Packing.Differences, Packing.Delete, Packing.Matching and
Packing.Obstruction. The proof after them works at the actual recorded
pivot set of the response space, including the case of a specified trace
of derivatives with respect to input slots alone. -/

namespace MultiplicationBudget.CutMultiplicity
open Polynomial CutRanks Variations
open BudgetAsymptotics.Circuit ReverseBounds SlotResponse
open Module Submodule
noncomputable section
set_option maxHeartbeats 1200000

namespace Counting
open Finset
open scoped Pointwise

section
variable {A D : Finset ℕ} {x y M : ℕ}

/-- Avoid truncated subtraction on natural numbers. -/
def pairs (A : Finset ℕ) (x y : ℕ) := (A ×ˢ A).filter fun p => p.1+x=p.2+y

lemma pair_mem {p : ℕ × ℕ} :
    p ∈ pairs A x y ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1+x=p.2+y := by
  rw [pairs,mem_filter,mem_product,and_assoc]

lemma diagonal (A : Finset ℕ) (x : ℕ) : (pairs A x x).card = A.card := by
  have eq : pairs A x x = A.diag := by ext p; simp [pair_mem,mem_diag];aesop
  rw [eq,Finset.diag_card]

def Multiplicity (A : Finset ℕ) (M : ℕ) :=
  ∀ x y : ℕ, x ≠ y → (pairs A x y).card ≤ M

lemma energy (A D : Finset ℕ) :
    addEnergy A D = ∑ p ∈ D ×ˢ D, (pairs A p.1 p.2).card := by
  simp only [addEnergy,pairs,Finset.card_filter]
  rw [Finset.sum_product,Finset.sum_comm]

lemma energy_bound (h : Multiplicity A M) (D : Finset ℕ) :
    addEnergy A D ≤ D.card*A.card + (D.card^2-D.card)*M := by
  rw [energy]
  have bound : ∑ p ∈ D ×ˢ D, (pairs A p.1 p.2).card ≤
      ∑ p ∈ D ×ˢ D, if p.1=p.2 then A.card else M := by
    apply Finset.sum_le_sum
    intro p _
    split
    · rename_i eq
      rw [eq,diagonal]
    exact h _ _ (by assumption)
  apply bound.trans
  rw [Finset.sum_product]
  have each (x : ℕ) (hx : x ∈ D) :
      (∑ y ∈ D, if x=y then A.card else M)=A.card + (D.card-1)*M := by
    rw [←Finset.add_sum_erase _ _ hx,ite_eq_left rfl]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => M) (fun y hy => ite_eq_right
      (Finset.mem_erase.mp hy).1.symm),Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem hx]
  rw [Finset.sum_congr rfl each,Finset.sum_const,smul_eq_mul,Nat.mul_add,←Nat.mul_assoc,
    Nat.mul_sub,Nat.mul_one,←sq]

theorem lower (h : Multiplicity A M) (D : Finset ℕ) :
    A.card^2*D.card^2 ≤ (sums A D).card*(D.card*A.card+(D.card^2-D.card)*M) := by
  have eq : A + D = sums A D := rfl
  rw [←eq]
  exact (le_card_add_mul_addEnergy A D).trans (Nat.mul_le_mul_left _ (energy_bound h D))
end

section
variable {A : Finset ℕ} {x y a b : ℕ}

lemma first_singleton (A : Finset ℕ) (x y b : ℕ) :
    ((pairs A x y).filter fun p => p.1=b).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  rintro ⟨p,q⟩ hp ⟨u,v⟩ hu
  obtain ⟨f,e⟩ := mem_filter.mp hp
  obtain ⟨g,d⟩ := mem_filter.mp hu
  have e₁ := (pair_mem.mp f).2.2
  have e₂ := (pair_mem.mp g).2.2
  simp only [Prod.mk.injEq] at *
  omega

lemma second_singleton (A : Finset ℕ) (x y a : ℕ) :
    ((pairs A x y).filter fun p => p.2=a).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  rintro ⟨p,q⟩ hp ⟨u,v⟩ hu
  obtain ⟨f,e⟩ := mem_filter.mp hp
  obtain ⟨g,d⟩ := mem_filter.mp hu
  have e₁ := (pair_mem.mp f).2.2
  have e₂ := (pair_mem.mp g).2.2
  simp only [Prod.mk.injEq] at *
  omega

/-- For a fixed nonzero difference, choosing one ordered pair rules out
at most three pairs including itself. -/
lemma deletion (h : (a,b) ∈ pairs A x y) :
    (pairs A x y).card ≤ (pairs (A \ {a,b}) x y).card + 3 := by
  let P := pairs A x y
  let F := P.filter fun p => p.1=b
  let G := P.filter fun p => p.2=a
  let Q := pairs (A \ {a,b}) x y
  have pivot : a+x=b+y := (pair_mem.mp h).2.2
  have sub : P ⊆ Q ∪ {(a,b)} ∪ F ∪ G := by
    rintro ⟨c,d⟩ mem
    have fd := pair_mem.mp mem
    by_cases cb : c=b
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem,cb⟩))
    by_cases da : d=a
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,da⟩)
    apply mem_union_left
    apply mem_union_left
    simp only [mem_union,mem_singleton,Prod.mk.injEq,Q,pair_mem,mem_sdiff,mem_insert] at *
    grind
  have one : F.card ≤ 1 := first_singleton ..
  have two : G.card ≤ 1 := second_singleton ..
  have h₀ := Finset.card_le_card sub
  have h₁ := Finset.card_union_le Q {(a,b)}
  have h₂ := Finset.card_union_le (Q ∪ {(a,b)}) F
  have h₃ := Finset.card_union_le (Q ∪ {(a,b)} ∪ F) G
  rw [Finset.card_singleton] at h₁
  change P.card ≤ Q.card+3
  omega
end

section
variable {A : Finset ℕ} {x y a b h : ℕ}

def edge (a b : ℕ) (z : Bool) := if z then b else a

def pushEdge (a b : ℕ) (f : Fin h × Bool → ℕ) (p : Fin (h+1) × Bool) : ℕ :=
  Fin.cases (motive := fun _ => ℕ) (edge a b p.2) (fun i => f (i,p.2)) p.1

lemma prep_inj {f : Fin h × Bool → ℕ} (inj : Function.Injective f)
    (away : ∀ j, f j ∈ A \ {a,b}) (ne : a ≠ b) : Function.Injective (pushEdge a b f) := by
  rintro ⟨i,s⟩ ⟨j,t⟩
  refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun v => ?_) j
  · cases s <;> cases t <;> simp [pushEdge,edge,ne,ne.symm]
  · have out := (Finset.mem_sdiff.mp (away (v,t))).2
    cases s <;> simp [pushEdge,edge] at out ⊢ <;> grind
  · have out := (Finset.mem_sdiff.mp (away (u,s))).2
    cases t <;> simp [pushEdge,edge] at out ⊢ <;> grind
  simp [pushEdge,inj.eq_iff]

theorem matching (ne : x ≠ y) (many : 3*h ≤ (pairs A x y).card) :
    ∃ f : Fin h × Bool → ℕ, Function.Injective f ∧ (∀ j, f j ∈ A) ∧
      ∀ i, f (i,false)+x=f (i,true)+y := by
  induction h generalizing A with
  | zero =>
    exact ⟨fun p => Fin.elim0 p.1,fun p => Fin.elim0 p.1,fun p => Fin.elim0 p.1,fun i => Fin.elim0 i⟩
  | succ h ih =>
    obtain ⟨⟨a,b⟩,hit⟩ := Finset.card_pos.mp (show 0 < (pairs A x y).card by omega)
    have le := deletion hit
    obtain ⟨f,inj,away,eq⟩ := ih (A := A \ {a,b}) (by omega)
    have sep : a ≠ b := by have : a+x=b+y := (pair_mem.mp hit).2.2;omega
    refine ⟨pushEdge a b f,prep_inj inj away sep,?_,?_⟩
    · rintro ⟨i,s⟩
      refine Fin.cases ?_ (fun u => ?_) i
      · cases s
        · exact (pair_mem.mp hit).1
        exact (pair_mem.mp hit).2.1
      exact (mem_sdiff.mp (away (u,s))).1
    intro i
    exact Fin.cases (motive := fun j => pushEdge a b f (j,false)+x =
      pushEdge a b f (j,true)+y) (pair_mem.mp hit).2.2 (fun j => eq j) i

def Repeated (A : Finset ℕ) (h : ℕ) :=
  ∃ f : Fin h × Bool → ℕ, Function.Injective f ∧ (∀ j, f j ∈ A) ∧
    ∀ i j, f (i,false)+f (j,true)=f (i,true)+f (j,false)

theorem controlled (clean : ¬Repeated A h) : Multiplicity A (3*h) := by
  intro x y ne
  by_contra! bad
  obtain ⟨f,inj,mem,eq⟩ := matching ne bad.le
  exact clean ⟨f,inj,mem,fun i j => by have := eq i;have := eq j;omega⟩
end

section
variable {A D B : Finset ℕ} {k l r c h M e u : ℕ}

lemma drop (h : Multiplicity A M) (size : A.card ≤ B.card) :
    A.card^2 ≤ (sums A B).card*(1+M) := by
  by_cases empty : B.card=0
  · rw [show A.card=0 by omega];simp
  have pos : 0 < B.card := Nat.pos_of_ne_zero empty
  have small : B.card*A.card + (B.card^2-B.card)*M ≤ (1+M)*B.card^2 := by
    rw [add_mul,one_mul,mul_comm M (B.card^2)]
    apply Nat.add_le_add
    · rw [sq]; exact Nat.mul_le_mul_left _ size
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos 2)
  rw [mul_assoc (sums A B).card]
  exact (lower h B).trans (Nat.mul_le_mul_left _ small)
end

end Counting

/-- A collection of ordered pairs, with all 2J endpoints distinct and
a single nonzero signed difference. -/
def EqualDifferences (A : Finset ℕ) (J : ℕ) : Prop :=
  ∃ δ : ℤ, δ ≠ 0 ∧ ∃ f : Fin J × Bool → ℕ, Function.Injective f ∧
    (∀ j, f j ∈ A) ∧ ∀ i, (f (i,true) : ℤ) - f (i,false) = δ

variable {A B D : Finset ℕ} {r E J : ℕ}

private lemma oriented (matchings : Counting.Repeated A J) : EqualDifferences A J := by
  obtain ⟨f,hf,mem,common⟩ := matchings
  by_cases hJ : J=0
  · exact ⟨1,one_ne_zero,f,hf,mem,fun i => False.elim (by have := i.isLt; omega)⟩
  let j : Fin J := ⟨0,Nat.pos_of_ne_zero hJ⟩
  have ne : f (j,true) ≠ f (j,false) :=
    fun h => (by simp : (j,true) ≠ (j,false)) (hf h)
  refine ⟨(f (j,true) : ℤ) - f (j,false),by omega,f,hf,mem,?_⟩
  intro i
  have := common i j
  omega

/-- The energy inequality with the two actual pivot counts. -/
theorem differences_of_small_sumset (size : A.card ≤ B.card)
    (upper : (sums A B).card ≤ E)
    (large : E * (1 + 3 * J) < A.card ^ 2) : EqualDifferences A J := by
  apply oriented
  by_contra absent
  exact large.not_ge ((Counting.drop (Counting.controlled absent) size).trans
    (Nat.mul_le_mul_right _ upper))

variable {K : Type} [Field K] {V U : Space K} {m n : ℕ}

/-- The exact space-rank version, directly at the specified pivot sets.
The loss E only bounds the actual quotient dimension. -/
theorem differences_at_cut
    (hv : Pivots V D) (hu : Pivots U B) (finiteV : Bound V n) (finiteU : Bound U m)
    (sub : A ⊆ D) (high : ∀ a ∈ A, r < a) (size : A.card ≤ B.card)
    (loss : finrank K (highQuotient V U r) ≤ E)
    (large : E * (1 + 3 * J) < A.card ^ 2) : EqualDifferences A J := by
  refine differences_of_small_sumset size ?_ large
  have inc : sums A B ⊆ overflows r D B := by
    intro j hj
    obtain ⟨a,ha,z,hz,rfl⟩ := (sum_mem_iff j).mp hj
    exact Finset.mem_filter.mpr ⟨(sum_mem_iff _).mpr ⟨a,sub ha,z,hz,rfl⟩,
      (high _ ha).trans_le (Nat.le_add_right ..)⟩
  let W := V * U ⊔ low K r
  have finite : FiniteDimensional K W := ((finiteV.mul finiteU).sup (low_bound K r)).finite
  have dim := ((low K r).comap W.subtype).finrank_quotient_add_finrank
  rw [(Submodule.comapSubtypeEquivOfLe (show low K r ≤ W from le_sup_right)).finrank_eq,
    low_dim] at dim
  change finrank K (highQuotient V U r) + (r+1) = finrank K W at dim
  have h := pivot_sums hv hu finiteV finiteU r
  change (overflows r D B).card + (r+1) ≤ finrank K W at h
  have := Finset.card_le_card inc
  omega

variable [CharZero K] {P : Route K} {p : K[X]} {k l b : ℕ}

/-- At every allowed budget m, the actual responses from a fixed input-slot
trace suffice. No numerical surrogate for the number of pivots is needed. -/
theorem actual_slot_differences (valid : P.Valid b (k+l)) (budget : k+l ≤ m)
    (hd : p.natDegree=r)
    (hi : AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val))
    {R v : Fin (2*l+1) → K[X]} (tr : Trace p (P.V k) l R v)
    (hv : Pivots (P.V k) D) (hu : Pivots (slots R) B)
    (sub : A ⊆ D) (high : ∀ a ∈ A, r < a) (size : A.card ≤ B.card)
    (large : (m^2 + 4*m + 1 - r) * (1 + 3*J) < A.card^2) :
    EqualDifferences A J := by
  have rank := (input_slot_rank valid (Nat.zero_le k) hd hi tr).2
  have mono : totalCost (k+l) ≤ m^2+4*m+1 :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.pow_le_pow_left budget 2)
      (Nat.mul_le_mul_left 4 budget)) 1
  exact differences_at_cut hv hu (history_bound (valid.history (Nat.le_add_right k l)))
    ((columns R).mono (slots_le R)) sub high size (by omega) large

#print axioms differences_of_small_sumset
#print axioms differences_at_cut
#print axioms actual_slot_differences
end
end MultiplicationBudget.CutMultiplicity
