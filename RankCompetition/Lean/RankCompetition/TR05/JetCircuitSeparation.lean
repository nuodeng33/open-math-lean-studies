module

public import RankCompetition.TR05.JetCircuitSend

/-!
Place the two incoming packets at opposite ends of the grid.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
namespace Circuit
open Polynomial
variable {I A B : Type} {s d r : ℕ}

variable {a b o p k : ℕ}

def early {a : ℕ} (ha : 0 < a) (o : ℕ) (i : ℕ) : Fin a :=
  ⟨(o+i)%a,Nat.mod_lt _ ha⟩

def late {a : ℕ} (ha : 0 < a) (i : ℕ) : Fin a := ⟨a-1-i,by omega⟩

theorem early_distinct {ha : 0 < a} (h : o+p ≤ a) : Distinct (early ha o) p := by
  intro i hi j hj he
  have ht := congrArg Fin.val he
  simp only [early,Nat.mod_eq_of_lt (by omega : o+i < a),Nat.mod_eq_of_lt (by omega : o+j < a)] at ht
  omega

theorem late_distinct {ha : 0 < a} (h : k ≤ a) : Distinct (late ha) k := by
  intro i hi j hj he
  have ht := congrArg Fin.val he
  simp only [late] at ht
  omega

theorem separated {ha : 0 < a} {i : Fin a} (h : o+p ≤ a)
    (x : band (early ha 0) o i) (y : band (early ha o) p i) : False := by
  obtain ⟨j,hj,rfl⟩ := x
  obtain ⟨l,hl,he⟩ := y
  have ht := congrArg Fin.val he
  simp only [early,zero_add,Nat.mod_eq_of_lt (by omega : j < a),Nat.mod_eq_of_lt (by omega : o+l < a)] at ht
  omega

theorem opposite {ha : 0 < a} {i : Fin a} (h : o+p+k ≤ a)
    (x : band (early ha o) p i) (y : band (late ha) k i) : False := by
  obtain ⟨j,hj,rfl⟩ := x
  obtain ⟨l,hl,he⟩ := y
  have ht := congrArg Fin.val he
  simp only [early,late,Nat.mod_eq_of_lt (by omega : o+j < a)] at ht
  omega

theorem meeting {ha : 0 < a} {i : Fin a} (hu : o+p+k ≤ a+1)
    (x : band (early ha o) p i) (y : band (late ha) k i) :
    i = early ha o (p-1) := by
  obtain ⟨j,hj,rfl⟩ := x
  obtain ⟨l,hl,he⟩ := y
  have ht := congrArg Fin.val he
  simp only [early,late,Nat.mod_eq_of_lt (by omega : o+j < a)] at ht
  rw [show p-1=j by omega]

theorem own_main {ha : 0 < a} {hb : 0 < b} (hab : a ≤ b) (h : o+p ≤ a) (x : Fin a) (y : Fin b)
    (hs : axes (early ha 0) (early hb 0) o x y) (ht : rect (early ha o) (early hb o) p p x y) :
    False := hs.elim (fun e => separated h e ht.1) (fun e => separated (h.trans hab) e ht.2)

theorem own_side {ha : 0 < a} {hb : 0 < b} (hab : a ≤ b) (h : o+k ≤ a) (x : Fin a) (y : Fin b)
    (hs : axes (early ha 0) (early hb 0) o x y) (ht : rect (late ha) (late hb) k k x y) :
    False := hs.elim (fun e => opposite (by omega) e ht.1) (fun e => opposite (by omega) e ht.2)

end Circuit

end RankCompetition.TR05.Jet
