module

public import LogRank.JointAddressRobust
public import LogRank.SlotMenuClosed

/-! The target is supported on a single pair of base words. It is a
real table on the whole rectangle and is zero on the complement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointAddress

open Finset Matrix LogRankConjecture StructureCompetition
open PairBlock SlotMenu RelayCost
open scoped Classical

variable {X Y I J : Type} {s d k : ℕ} {t : ℝ}

def cut (p : X → Prop) (q : Y → Prop) (F : X → Y → ℝ) (i : X) (y : Y) : ℝ :=
  if p i ∧ q y then F i y else 0

/-- The selected row and column multiply the two factors separately.
The two test indices in the crossed kernel remain unrestricted. -/
theorem cutLift [Fintype I] [Fintype J] {P : Matrix X I ℝ} {Q : Matrix Y J ℝ}
    {F : X → Y → ℝ} (p : X → Prop) (q : Y → Prop) (ht : 0 ≤ t)
    (hl : Lift F P Q t) : Lift (cut p q F) P Q t := by
  obtain ⟨Z,_,A,B,hA,hB,h⟩ := hl
  refine ⟨Z,inferInstance,fun i => if p i then A i else 0,
    fun y => if q y then B y else 0,?_,?_,?_⟩
  · intro i j
    by_cases hp : p i
    · simpa only [hp,ite_true] using hA i j
    simp [dotProduct,ht,hp]
  · intro y x
    by_cases hq : q y
    · simpa only [hq,ite_true] using hB y x
    simp [dotProduct,ht,hq]
  intro i y j x
  by_cases hp : p i
  · by_cases hq : q y
    · simpa only [cut,hp,hq,and_self,ite_true] using h i y j x
    simp [cut,hq,dotProduct]
  simp [cut,hp,dotProduct]

def probe (f : X → Y → Bool) (z : (Fin s → Bool) ≃ Fin (2^s))
    (R : Finset (Input X s d)) (S : Finset (Input Y s d))
    (x : Fin s → X) (y : Fin s → Y) : ↥R → ↥S → ℝ :=
  cut (fun i : ↥R => i.val.1 = x) (fun j : ↥S => j.val.1 = y)
    (fun i j => Paths.signed (block (table f s d z) R S) i j)

def targets (f : X → Y → Bool) (z : (Fin s → Bool) ≃ Fin (2^s))
    (R : Finset (Input X s d)) (S : Finset (Input Y s d)) : Set (↥R → ↥S → ℝ) :=
  Set.range fun w : (Fin s → X) × (Fin s → Y) => probe f z R S w.1 w.2

def menuCost (f : X → Y → Bool) (z : (Fin s → Bool) ≃ Fin (2^s))
    (R : Finset (Input X s d)) (S : Finset (Input Y s d)) (k : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  W (fun a : Policy ↥R ↥S k => attainable t a) (targets f z R S) j

variable {f : X → Y → Bool} {z : (Fin s → Bool) ≃ Fin (2^s)}
    {R : Finset (Input X s d)} {S : Finset (Input Y s d)}

theorem probe_on {x : Fin s → X} {y : Fin s → Y} {i : ↥R} {j : ↥S}
    (hi : i.val.1 = x) (hj : j.val.1 = y) :
    probe f z R S x y i j = Paths.signed (block (table f s d z) R S) i j :=
  ite_eq_left (And.intro hi hj)

theorem targets_finite [Fintype X] [Fintype Y] :
    (targets f z R S).Finite :=
  Set.finite_range _

theorem targets_compact [Fintype X] [Fintype Y] :
    IsCompact (targets f z R S) :=
  targets_finite.isCompact

theorem targets_nonempty [Nonempty X] [Nonempty Y] :
    (targets f z R S).Nonempty :=
  Set.range_nonempty _

end LogRank.JointAddress
