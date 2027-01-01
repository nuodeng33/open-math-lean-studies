import ConeActionError
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

namespace ConeAction

variable {R : Type*} [CommRing R] {v : AddValuation R (WithTop ℝ)}
    {a b : ℝ} {x y : R}

def lower (v : AddValuation R (WithTop ℝ)) (a : ℝ) (x : R) := ↑a ≤ v x

theorem weaken (h : lower v a x) (hle : b ≤ a) : lower v b x :=
  le_trans (WithTop.coe_le_coe.mpr hle) h

theorem mult (hx : lower v a x) (hy : lower v b y) : lower v (a + b) (x * y) := by
  unfold lower at *
  rw [v.map_mul, WithTop.coe_add]
  exact add_le_add hx hy

theorem plus (hx : lower v a x) (hy : lower v a y) : lower v a (x + y) :=
  v.map_le_add hx hy

theorem zero_bound : lower v a 0 := by simp [lower]

theorem unit_bound : lower v 0 1 := by simp [lower]

theorem unit_limit (h : lower v a 1) : a ≤ 0 := by simpa [lower] using h

theorem sum_bound {I : Type*} {g : I → R} {s : Finset I}
    (h : ∀ i ∈ s, lower v a (g i)) : lower v a (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero_bound (v := v) (a := a))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact plus (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem series_bound [TopologicalSpace R] {I : Type*} {g : I → R}
    (hs : HasSum g x) (hc : IsClosed {z | lower v a z})
    (ht : ∀ i, lower v a (g i)) : lower v a x := by
  apply hc.mem_of_tendsto hs
  exact Filter.Eventually.of_forall (fun _ => sum_bound (fun i _ => ht i))

end ConeAction
