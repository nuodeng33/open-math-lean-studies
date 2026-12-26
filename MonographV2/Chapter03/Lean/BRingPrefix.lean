import BRingTwelve

/-! Coordinates of the actual octic and twelfth-degree operands. The trailing linear, quadratic, quartic and constant rows are all retained. -/
namespace MultiplicationBudget.BOrderedRing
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

variable {K : Type} [CommRing K]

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

def backwards [Algebra ℚ K] (p : Prefix K) (j : K) : Source K :=
  let o := build p.u
  let a := solve p.u p.k p.l j (removeHigh o p.k p.l p.v)
  ⟨o,p.k,p.l,a,p.c-tail o,p.d-adjustLow o p.k p.l a,p.c₀,p.d₀⟩

lemma octic_eq (s : Source K) : (prefixData s).octic = s.J + C s.c₀ := by
  simp only [prefixData,Prefix.octic,Source.J,oct_eq,map_add,add_assoc]

lemma last_eq (s : Source K) : (prefixData s).last = s.B + C s.d₀ := by
  simp only [prefixData,Prefix.last,Source.B,Source.Q,map_add]
  rw [← add_assoc,← reconstruct]
  abel

lemma back_source [Algebra ℚ K] (s : Source K) (j : K) (h : s.h*j=1) :
    backwards (prefixData s) j = s := by
  simp only [backwards,prefixData,rebuild,high_left,recover _ _ _ _ _ h,add_sub_cancel_left]

lemma back_prefix [Algebra ℚ K] (p : Prefix K) (j : K) (h : p.h*j=1) :
    prefixData (backwards p j) = p := by
  simp only [backwards,prefixData,reread,return_rows _ _ _ _ _ h,high_right,
    add_sub_cancel]

end
end MultiplicationBudget.BOrderedRing
