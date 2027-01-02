module

public import LogRank.FoldWord
public import LogRank.SobolevKernel

/-! A fresh letter labels one column without changing the word cutoff. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Amber

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Sobolev
open scoped Classical
variable {Z I : Type} {d : ℕ}

def old (Z I : Type) : Z ↪ Z ⊕ I := ⟨Sum.inl, Sum.inl_injective⟩

def tag (Z : Type) (hd : 1 ≤ d) : I ↪ Key (Z ⊕ I) d where
  toFun i := ⟨[Sum.inr i],hd⟩
  inj' := by
    intro i j h
    have hh : [(Sum.inr i : Z ⊕ I)] = [Sum.inr j] := congrArg Subtype.val h
    simpa using hh

def getZ : Z ⊕ I → Option Z
  | .inl z => some z
  | .inr _ => none

def getI : Z ⊕ I → Option I
  | .inl _ => none
  | .inr i => some i

theorem split_length (l : List (Z ⊕ I)) :
    (l.filterMap getZ).length + (l.filterMap getI).length = l.length := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    cases z <;> simp [List.filterMap_cons,getZ,getI] <;> omega

def strip (a : Key (Z ⊕ I) d) : Key Z d :=
  ⟨a.val.filterMap getZ,by
    have h := (split_length a.val).trans_le a.property
    exact (Nat.le_add_right _ _).trans h⟩

def labels (a : Key (Z ⊕ I) d) : List I := a.val.filterMap getI

variable [Fintype Z] [Fintype I]

def marks (H : Matrix (Key Z d) I ℝ) : Coef (Z ⊕ I) d := fun a =>
  match labels a with
  | [i] => (down Z d *ᵥ H.col i) (strip a)
  | _ => 0

end LogRank.Amber
