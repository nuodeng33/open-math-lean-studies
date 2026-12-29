import OddZero
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Lattice
import Mathlib.Logic.Equiv.Fin.Basic

noncomputable section
namespace OddCube
variable {n : ℕ}

abbrev Domain (n : ℕ) := Cube (n+1+n+1)
abbrev board (n : ℕ) := surface (n+1+n+1)
abbrev Row (n : ℕ) := Fin (n+1) → Domain n → ℝ

structure OddRow (Y : Row n) : Prop where
  cont : ∀ i, ContinuousOn (Y i) (board n)
  odd : ∀ i x, x ∈ board n → Y i (-x) = -Y i x

def rowOf (L G : Row n) (i : Fin (n+1) ⊕ Fin n) (x : Domain n) : ℝ :=
  Sum.elim (fun j => L j x) (fun j => G j.succ x - G 0 x) i

theorem intersect (L G : Row n) (hl : OddRow L) (hg : OddRow G) :
    ∃ x ∈ board n, (∀ i, L i x = 0) ∧ (∀ i, G i x = G 0 x) := by
  let f : Domain n → Cube (n+1+n) :=
    fun x i => rowOf L G (finSumFinEquiv.symm i) x
  have hc : ContinuousOn f (board n) := by
    apply continuousOn_pi.mpr
    intro i
    change ContinuousOn (fun x => rowOf L G (finSumFinEquiv.symm i) x) _
    cases finSumFinEquiv.symm i with
    | inl j => exact hl.cont j
    | inr j => exact (hg.cont j.succ).sub (hg.cont 0)
  have ho (x : Domain n) (hx : x ∈ board n) : f (-x) = -f x := by
    funext i
    change rowOf L G (finSumFinEquiv.symm i) (-x) = -rowOf L G (finSumFinEquiv.symm i) x
    cases finSumFinEquiv.symm i with
    | inl j => exact hl.odd _ x hx
    | inr j =>
      change G j.succ (-x) - G 0 (-x) = -(G j.succ x - G 0 x)
      rw [hg.odd _ x hx,hg.odd _ x hx]
      linarith
  obtain ⟨x,hx,e⟩ := oddZero hc ho
  have h (j : Fin (n+1) ⊕ Fin n) : rowOf L G j x = 0 := by
    simpa [f] using congrFun e (finSumFinEquiv j)
  refine ⟨x,hx,fun i => h (.inl i),?_⟩
  intro i
  induction i using Fin.cases with
  | zero => rfl
  | succ i => exact sub_eq_zero.mp (h (.inr i))

end OddCube
