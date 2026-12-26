module

public import RankCompetition.TR05.TwinMotion

/-!
For each of the two matrix factors, distinguish a primary and
secondary coordinate per active pair. Coordinates outside that
list carry no assigned direction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Twin

open RankCompetition.TR05.Group
variable {A B C D I J L : Type}

def spike (o x : A) : ℝ := if x = o then 1 else 0

@[simp] theorem spike_here (a : A) : spike a a = 1 := by simp [spike]
theorem spike_away {a b : A} (h : b ≠ a) : spike a b = 0 := by simp [spike,h]

structure Side (A I : Type) where
  loc : I × Bool ↪ A

namespace Side

variable (s : Side A I)

def p (i : I) := s.loc (i,false)
def q (i : I) := s.loc (i,true)
def out (x : A) := ∀ i, x ≠ s.p i ∧ x ≠ s.q i

theorem trichotomy (x : A) :
    s.out x ∨ (∃ i, x = s.p i) ∨ (∃ i, x = s.q i) := by
  unfold out;by_contra! h
  obtain ⟨i,hi⟩ := h.1
  exact h.2.2 i (hi (h.2.1 i))

@[simp] theorem pp (i j : I) : s.p i = s.p j ↔ i=j := by simp [p]
@[simp] theorem qq (i j : I) : s.q i = s.q j ↔ i=j := by simp [q]
@[simp] theorem pq (i j : I) : s.p i ≠ s.q j := by simp [p,q]
@[simp] theorem qp (i j : I) : s.q i ≠ s.p j := by simp [p,q]
def single (i : I) := (spike (s.p i),spike (s.q i))

@[simp] theorem fst_p (i j : I) : (s.single i).1 (s.p j) = if j=i then 1 else 0 := by
  simp [single,spike]
@[simp] theorem snd_q (i j : I) : (s.single i).2 (s.q j) = if j=i then 1 else 0 := by
  simp [single,spike]

end Side

structure Frame (A B I : Type) where
  a : Side A I
  b : Side B I
  w : I ↪ ℝ

namespace Frame
variable (s : Frame A B I)

def node (i : I) : Node A B := (s.a.single i,s.b.single i)
def gauge (i : I) := check (s.a.p i) (s.a.q i) (s.b.p i)

variable [Fintype I] (v : I → Node A B) (u : I → Bool → Coeff)

def total (x : A) (y : B) (h : Bool) :=
  ∑ i, entry (s.node i) (v i) (rise (s.w i) h) (u i h) x y

end Frame

end RankCompetition.TR05.Twin
