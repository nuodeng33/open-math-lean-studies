module

public import AffineB.Twelve

/-! Coordinates of the actual octic and twelfth-degree operands. The trailing linear, quadratic, quartic and constant rows are all retained. -/
@[expose] public section
namespace MultiplicationBudget.AffineB
open Polynomial OrderedB
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 1800000

structure Source (K : Type) where
  o : OctInput K
  k : K
  l : K
  a : RawFour K
  j : Low K
  b : Low K
  c₀ : K
  d₀ : K

structure Prefix (K : Type) where
  u : OctHead K
  k : K
  l : K
  v : Residue K
  c : Low K
  d : Low K
  c₀ : K
  d₀ : K

variable {K : Type} [Field K]

def Prefix.h (p : Prefix K) := guard p.u p.k p.l
def Prefix.octic (p : Prefix K) := crown p.u + low p.c + C p.c₀
def Prefix.last (p : Prefix K) := pref p.u p.k p.l p.v + low p.d + C p.d₀

def Source.h (s : Source K) := guard (head s.o) s.k s.l
def Source.Q (s : Source K) := pivotal s.o s.k s.l s.a
def Source.J (s : Source K) := octRaw s.o + low s.j
def Source.B (s : Source K) := s.Q + low s.b + s.a.b • octRaw s.o

def prefixData (s : Source K) : Prefix K :=
  ⟨head s.o,s.k,s.l,addHigh s.o s.k s.l (spread (head s.o) s.k s.l s.a),
    tail s.o+s.j,adjustLow s.o s.k s.l s.a+s.b,s.c₀,s.d₀⟩

def backwards (p : Prefix K) : Source K :=
  let o := build p.u
  let a := solve p.u p.k p.l (removeHigh o p.k p.l p.v)
  ⟨o,p.k,p.l,a,p.c-tail o,p.d-adjustLow o p.k p.l a,p.c₀,p.d₀⟩

lemma octic_eq (s : Source K) : (prefixData s).octic = s.J + C s.c₀ := by
  simp only [prefixData,Prefix.octic,Source.J,oct_eq,map_add,add_assoc]

lemma last_eq (s : Source K) : (prefixData s).last = s.B + C s.d₀ := by
  simp only [prefixData,Prefix.last,Source.B,Source.Q,map_add]
  rw [← add_assoc,← reconstruct]
  abel

lemma back_source [CharZero K] (s : Source K) (h : s.h ≠ 0) :
    backwards (prefixData s) = s := by
  simp only [backwards,prefixData,rebuild,high_left,recover _ _ _ _ h,add_sub_cancel_left]

lemma back_prefix [CharZero K] (p : Prefix K) (h : p.h ≠ 0) :
    prefixData (backwards p) = p := by
  simp only [backwards,prefixData,reread,return_rows _ _ _ _ h,high_right,
    add_sub_cancel]

end
end MultiplicationBudget.AffineB
