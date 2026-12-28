module

public import StructureCompetition.PencilSelection.Observed

/-!
# Continuity and exact degree control of the eliminant

Only bounded-degree operations in the pencil variable occur.
The vector and gauge entries may vary with the full prefix.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology ThreeShared
open scoped Polynomial
noncomputable section

structure Spread (p : ℕ → ℝ[X]) (f : ℝ[X]) (d : ℕ) : Prop where
  limit : CoeffLimit p f
  bound : ∀ n, (p n).natDegree ≤ d

variable {p q : ℕ → ℝ[X]} {f g : ℝ[X]} {k d : ℕ} {a : ℕ → ℝ} {b : ℝ}

theorem spread_C (h : Tendsto a atTop (𝓝 b)) :
    Spread (fun n => C (a n)) (C b) 0 :=
  ⟨limit_C h,fun _ => by simp⟩

theorem spread_const (i : ℕ) : Spread (fun _ => (i : ℝ[X])) (i : ℝ[X]) 0 :=
  ⟨limit_const _,fun _ => by simp⟩

theorem Spread.add (h : Spread p f d) (h' : Spread q g d) :
    Spread (fun n => p n+q n) (f+g) d :=
  ⟨h.limit.add h'.limit,fun n => (natDegree_add_le _ _).trans (max_le (h.bound n) (h'.bound n))⟩

theorem Spread.sub (h : Spread p f d) (h' : Spread q g d) :
    Spread (fun n => p n-q n) (f-g) d :=
  ⟨h.limit.sub h'.limit,fun n => (natDegree_sub_le _ _).trans (max_le (h.bound n) (h'.bound n))⟩

theorem Spread.neg (h : Spread p f d) : Spread (fun n => -p n) (-f) d :=
  ⟨h.limit.neg,fun n => by rw [natDegree_neg]; exact h.bound n⟩

theorem Spread.mul (h : Spread p f d) (h' : Spread q g k) :
    Spread (fun n => p n*q n) (f*g) (d+k) :=
  ⟨h.limit.mul h'.limit,fun n => natDegree_mul_le.trans (Nat.add_le_add (h.bound n) (h'.bound n))⟩

theorem Spread.sq (h : Spread p f d) : Spread (fun n => p n^2) (f^2) (d+d) := by
  simpa only [pow_two] using h.mul h

def Forms (m : ℕ → Quadratic ℝ[X]) (l : Quadratic ℝ[X]) : Prop :=
  Spread (fun n => (m n).a) l.a 0 ∧ Spread (fun n => (m n).b) l.b 2 ∧
    Spread (fun n => (m n).c) l.c 3

theorem spread_side {m a b c p i x u v w k : ℕ → ℝ[X]}
    {M A B D P I X U V W K : ℝ[X]} (hm : Spread m M 1)
    (ha : Spread a A 1) (hb : Spread b B 1) (hc : Spread c D 1)
    (hp : Spread p P 1) (hi : Spread i I 1) (hx : Spread x X 1)
    (hu : Spread u U 0) (hv : Spread v V 0) (hw : Spread w W 0) (hk : Spread k K 0) :
    Forms (fun n => side (m n) (a n) (b n) (c n) (p n) (i n) (x n) (u n) (v n) (w n) (k n))
      (side M A B D P I X U V W K) := by
  have h₂ : Spread (fun _ => (2:ℝ[X])) 2 0 := by simpa using spread_const 2
  have h₄ : Spread (fun _ => (4:ℝ[X])) 4 0 := by simpa using spread_const 4
  have h₈ : Spread (fun _ => (8:ℝ[X])) 8 0 := by simpa using spread_const 8
  have hN := (((h₂.mul hb).mul hc).add (hk.mul hb.sq))
  have hT := (h₂.mul ha).mul hb
  have h₁ := (ha.sq.mul hw).add (hN.mul hu)
  have h₃ := (h₄.mul hm).mul ((hp.mul hw).add (hx.mul hu))
  have h₅ := ((h₂.neg.mul (h₁.sub h₃)).add (hT.mul hv)).sub ((h₂.mul ha).mul hc)
  have h₆ := ((ha.sq.mul hx).add (hN.mul hp)).sub (((h₄.mul hm).mul hp).mul hx)
  exact ⟨((((h₈.neg.mul hu).mul hw).sub (h₄.mul hv)).add (h₂.mul hk)),
    (h₅.add ((h₄.mul hm).mul hi)).sub (hk.mul hT),
    (h₂.mul h₆).sub (hT.mul hi)⟩

theorem spread_eliminate {m : ℕ → ℝ[X]} {M : ℝ[X]} (hm : Spread m M 1)
    {l k : ℕ → Quadratic ℝ[X]} {L K : Quadratic ℝ[X]}
    (hl : Forms l L) (hk : Forms k K) :
    Spread (fun n => eliminate (m n) (l n) (k n)) (eliminate M L K) 7 := by
  obtain ⟨a,b,c⟩ := hl
  obtain ⟨d,e,f⟩ := hk
  exact (((a.mul e).sub (d.mul b)).mul ((b.mul f).sub (e.mul c))).sub
    (hm.mul ((a.mul f).sub (d.mul c)).sq)

end
end StructureCompetition.PencilSelection
