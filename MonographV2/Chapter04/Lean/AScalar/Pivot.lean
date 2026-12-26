module

public import AScalar.Parameters

/-! MEAN-PAIR. The canonical operands at a pivot can have their constants removed in any later product. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


structure Pivot (A : Type) (m : ℕ) where
  old : Space ℝ
  slots : Slots old A
  P : ℝ[X]
  high : Top m P
  lower : Cap old (m-1)
  pos : 0 < m

variable {A B : Type}

def Pivot.rows (x : Pivot A m) := addRow x.old x.P
def Pivot.all (x : Pivot A m) : Slots x.rows (A × ℝ) := x.slots.next x.P
def Pivot.atHead (x : Pivot A m) (a : A) := x.slots.put x.P a

lemma Pivot.cap (x : Pivot A m) : Cap x.rows m :=
  (x.lower.add x.high.cap).mono (by omega)

lemma Pivot.top (x : Pivot A m) (a : A) : Top m (x.atHead a) :=
  x.slots.top x.lower (Nat.sub_lt x.pos (by decide)) x.high a

lemma Pivot.mem (x : Pivot A m) (a : A) : x.atHead a ∈ x.rows :=
  x.slots.insert (newRow _ _) le_sup_left a

lemma Pivot.get (x : Pivot A m) (hf : f ∈ x.rows) (df : f.natDegree = m) (mf : f.Monic) :
    ∃ a c, f = x.atHead a + C c :=
  x.slots.extract x.lower (Nat.sub_lt x.pos (by decide)) x.high hf df mf

def Pivot.gate (x : Pivot A m) (y : Pivot B n) (a : A) (b : B) : Pivot (A × ℝ) (m+n) where
  old := x.rows
  slots := x.all
  P := y.atHead b * x.atHead a
  high := by rw [mul_comm];exact (x.top a).mul (y.top b)
  lower := x.cap.mono (by have := y.pos;omega)
  pos := by have := x.pos;omega

lemma Pivot.via (x : Pivot A m) (y : Pivot B n) (sub : y.rows ≤ x.rows) (a : A) (b : B) :
    Via x.rows m n (x.gate y a b).rows :=
  ABCCommon.via_order (sub (y.mem b)) (x.mem a) (.inr ⟨(y.top b).degree,(x.top a).degree⟩)
    x.pos y.pos

lemma Pivot.inverse (x : Pivot A m) (y : Pivot B n)
    (drop : ∀ g ∈ x.rows, g.natDegree = n → g ∈ y.rows) (h : Via x.rows m n V) :
    ∃ a b, V = (x.gate y a b).rows := by
  obtain ⟨f,hf,g,hg,mf,mg,df,dg,rfl⟩ := h
  obtain ⟨a,c,he⟩ := x.get hf df mf
  obtain ⟨b,d,hk⟩ := y.get (drop _ hg dg) dg mg
  exact ⟨a,b,by rw [mul_comm];exact erase_constants hg hf hk he x.all.one⟩

end
end MultiplicationBudget.AScalar
