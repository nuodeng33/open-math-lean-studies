module

public import PairBReal.Main
public import PairCReal.Main

/-! PAIR-CHARTS. The B and C scalar histories as six products with ordered degrees and unrestricted final linear readout. -/
@[expose] public section
namespace MultiplicationBudget.BCScalar
open Filter Topology Set ABCCommon Polynomial PairPrefix
noncomputable section

inductive Kind | B | C

def Kind.m : Kind → ℕ | .B => 20 | .C => 24
def Kind.n : Kind → ℕ | .B => 12 | .C => 8
def Kind.k : Kind → ℕ | .B => 8 | .C => 12

def Kind.relation : Kind → ℝ[X] → ℝ[X] → Prop | .B => Pair | .C => Pair12
def Kind.prefix : Kind → ℝ[X] → ℝ[X] → Base
  | .B => PairBReal.solveBase
  | .C => PairCReal.solveBase

structure Stage (s : Kind) (A W Y : Space ℝ) : Prop where
  run : Grow 3 A
  four : Via A 8 4 W
  five : Via W 12 s.k Y

def Path (s : Kind) (P : ℝ[X]) := P.natDegree = 32 ∧ ∃ A W Y Z,
  Stage s A W Y ∧ Via Y s.m s.n Z ∧ P ∈ Z

def Joint (s : Kind) (G D : ℝ[X]) :=
  (vec s.m G,vec s.n D) ∈ closure (joint s.m s.n s.relation)

variable {A W Y Z : Space ℝ} {G D F f g w P : ℝ[X]} {p : Base} {s : Kind}
  {m n k : ℕ} {a b c t : ℝ}

lemma Kind.fifth (s : Kind) : s.m = 12+s.k := by cases s <;> rfl

lemma Kind.sixth (s : Kind) : s.m+s.n = 32 := by cases s <;> rfl

lemma Kind.bounds (s : Kind) : 12 < s.m ∧ 1 < s.n ∧ s.n < s.m := by cases s <;> decide

theorem Path.computes (h : Path s P) : Computes (inputs ℝ) 6 P := by
  obtain ⟨_,_,_,_,_,h,h₆,hP⟩ := h
  exact (h₆.grow (h.five.grow (h.four.grow h.run))).computes hP

lemma Stage.cap4 (h : Stage s A W Y) : Cap W 12 :=
  h.four.cap h.run.cap (by decide)

lemma Stage.cap5 (h : Stage s A W Y) : Cap Y s.m := by
  rw [s.fifth]
  exact h.five.cap h.cap4 (by omega)

lemma Stage.tower (h : Stage s A W Y) : ∃ b H₀, Tower A b H₀ := by
  obtain ⟨f,hf,_,_,_,_,df,_,_⟩ := h.four
  exact three_tower h.run hf (by omega)

lemma Stage.old (h : Stage s A W Y) (hg : D ∈ Y) (hd : D.natDegree = s.n) : D ∈ W := by
  have hb := s.bounds
  have he := s.fifth
  exact h.five.cut h.cap4 (by omega) hg (by omega)

lemma Stage.relation (h : Stage s A W Y) (hg : G ∈ Y) (hd : D ∈ W) : s.relation G D := by
  cases s
  · exact ⟨_,h.five.grow (h.four.grow h.run),hg,h.five.le hd⟩
  obtain ⟨u,hu,v,hv,_,_,du,dv,rfl⟩ := h.five
  exact ⟨_,h.four.grow h.run,u,hu,v,hv,du,dv,hg,oldRow hd⟩

lemma stage_of_relation (h : s.relation G D) (hg : Head s.m G) (hd : Head s.n D) :
    ∃ A W Y, Stage s A W Y ∧ G ∈ Y ∧ D ∈ W := by
  cases s
  · obtain ⟨_,_,A,W,Y,_,h₃,h₄,h₅,hg',hd',_⟩ := Pair.twenty h hg.degree hd.degree
    exact ⟨A,W,Y,⟨h₃,h₄,h₅⟩,hg',hd'⟩
  obtain ⟨_,_,A,W,Y,_,h₃,h₄,h₅,hg',hd',_⟩ := Pair12.twentyFour h hd.degree
  exact ⟨A,W,Y,⟨h₃,h₄,h₅⟩,hg',hd'⟩

end
end MultiplicationBudget.BCScalar
