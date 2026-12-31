import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Field.Defs

noncomputable section

namespace PairLattice

variable {ι F V : Type*} [Fintype ι] [LinearOrder ι] [Field F]

abbrev Match (ι : Type*) := {p : ι → ι // Function.Involutive p}

def moved (p : Match ι) : Finset ι :=
  Finset.univ.filter fun i => p.val i ≠ i

theorem mem_move {p : Match ι} {i : ι} : i ∈ moved p ↔ p.val i ≠ i := by
  simp [moved]

def entry (h : V → F) (b : V → V → F) (x : ι → V) (p : Match ι) (i : ι) : F :=
  if p.val i = i then h (x i) else if i < p.val i then b (x i) (x (p.val i)) else 1

def readout (h : V → F) (b : V → V → F) (x : ι → V) (p : Match ι) : F :=
  ∏ i, entry h b x p i

structure Test (h : V → F) (b : V → V → F) (x : ι → V) (p : Match ι) : Prop where
  fixed : ∀ i, p.val i = i → h (x i) ≠ 0
  killed : ∀ i, p.val i ≠ i → h (x i) = 0
  see : ∀ i j, i < j → p.val i ≠ i → p.val j ≠ j →
              (b (x i) (x j) ≠ 0 ↔ p.val i = j)

variable {h : V → F} {b : V → V → F} {x : ι → V} {p q : Match ι}

omit [Fintype ι] [LinearOrder ι] in
theorem partner {i : ι} (hp : p.val i ≠ i) : p.val (p.val i) ≠ p.val i :=
  by rw [p.property i]; exact Ne.symm hp

theorem self (t : Test h b x p) : readout h b x p ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  unfold entry
  split
  · exact t.fixed i ‹_›
  next hi =>
    split
    · exact (t.see i _ ‹_› hi (partner hi)).mpr rfl
    · exact one_ne_zero

theorem trace {i : ι} (hq : readout h b x q ≠ 0) : entry h b x q i ≠ 0 :=
  (Finset.prod_ne_zero_iff.mp hq) i (Finset.mem_univ i)

theorem detect (t : Test h b x p) (hq : readout h b x q ≠ 0)
    (hsize : (moved q).card ≤ (moved p).card) : p=q := by
  have sub : moved p ⊆ moved q := by
    intro i hi
    apply mem_move.mpr
    intro eq
    have hs := trace (i := i) hq
    rw [entry,ite_eq_left eq,t.killed i (mem_move.mp hi)] at hs
    exact hs rfl
  have eq := Finset.eq_of_subset_of_card_le sub hsize
  have agree (i : ι) (hi : i < q.val i) : p.val i = q.val i := by
    have hm : q.val i ≠ i := ne_of_gt hi
    have hy : ∀ j, q.val j ≠ j → p.val j ≠ j := by
      intro j hf
      rw [←mem_move,eq]
      exact mem_move.mpr hf
    have hs := trace (i := i) hq
    rw [entry,ite_eq_right hm,ite_eq_left hi] at hs
    exact (t.see i (q.val i) hi (hy i hm) (hy _ (partner hm))).mp hs
  apply Subtype.ext
  funext i
  rcases lt_trichotomy i (q.val i) with ht|ht|ht
  · exact agree i ht
  · by_contra hn
    have hm : p.val i ≠ i := fun he => hn (he.trans ht)
    exact mem_move.mp (sub (mem_move.mpr hm)) ht.symm
  · have hf := agree (q.val i) (by rw [q.property i]; exact ht)
    rw [q.property i] at hf
    exact (congrArg p.val hf).symm.trans (p.property _)

end PairLattice
