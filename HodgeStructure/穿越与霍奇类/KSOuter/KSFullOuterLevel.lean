import KSFullOuterLeaf
import Mathlib.Topology.Connected.Clopen

namespace KSOuter.Atlas
open KSSeed Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

variable {I B : Type*} [Fintype B] [DecidableEq B] (S : Shape I B)

def levelAt (z : Ambient B) := ∀ j, S.free j = false →
  quotient (lambda (applyRows S.chart.rows z j)) = 0

def levelSet := {x : Base B | levelAt S (chart x x)}

def same (z w : Ambient B) := ∀ j, S.free j = false →
  applyRows S.chart.rows z j = applyRows S.chart.rows w j

theorem lambdaAdd (x y : Pair) : lambda (x+y) = lambda x+lambda y := by
  apply Prod.ext <;> simp [lambda,mul_add]

omit [Fintype B] [DecidableEq B] in
theorem equivalent {z w : Ambient B} (e : project z = project w) :
    ∃ a, embed a = z-w := by
  have h (j : B) : ∃ k, displacement k = z j-w j := by
    apply (quotientKernel _).mp
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun e j)
  choose a ha using h
  exact ⟨a,funext ha⟩

theorem onLevel (z : Ambient B) : project z ∈ levelSet S ↔ levelAt S z := by
  change levelAt S (chart (project z) (project z)) ↔ _
  have p := first z
  rw [eq_sub_iff_add_eq] at p
  rw [←p,add_comm (embed _)]
  simp only [levelAt,map_add,onLattice,Pi.add_apply,lambdaAdd]
  simp [embed,linearLambda,projectDisplacement]

theorem sameSym {z w : Ambient B} (h : same S z w) : same S w z :=
  fun j hj => (h j hj).symm

theorem supportIff (z w : Ambient B) : S.onSupport w z ↔ same S z w := by
  simp only [Shape.onSupport,same,map_sub,Pi.sub_apply,sub_eq_zero]

theorem transferLeaf {z w : Ambient B} (t : Ambient B) (h : same S z w)
    (p : project z ∈ leaf S t) : project w ∈ leaf S t := by
  obtain ⟨x,hx⟩ := p
  obtain ⟨a,ha⟩ := equivalent (z:=S.parameter t x) hx
  suffices k : S.onSupport t (w+embed a) by
    rw [←projectLattice w a]
    exact onLeaf S t _ k
  intro j hj
  rw [ha,show w+(S.parameter t x-z)-t = (w-z)+(S.parameter t x-t) by abel,
      map_add,Pi.add_apply,S.inSupport _ _ _ hj,add_zero,map_sub,Pi.sub_apply,h j hj,sub_self]

theorem contained (t : Ambient B) (p : levelAt S t) : leaf S t ⊆ levelSet S := by
  rintro _ ⟨x,rfl⟩
  apply (onLevel S (S.parameter t x)).mpr
  intro j hj
  rw [(supportIff S _ _).mp (S.inSupport t x) j hj]
  exact p j hj

theorem fixedNearby (u : Pair) : ∀ᶠ v in 𝓝 u, quotient v = quotient u → v=u := by
  filter_upwards [KSSeed.chartNear u] with v hv e
  rw [e,offsetVal] at hv
  exact sub_eq_zero.mp (by
    calc
      v-u = v+(localZ (quotient u) (quotient u)-u) - localZ (quotient u) (quotient u) := by abel
      _ = 0 := by rw [←hv,sub_self])

theorem nearby (x : Base B) (h : x ∈ levelSet S) :
    ∀ᶠ y in 𝓝 x, y ∈ levelSet S → same S (chart x y) (chart x x) := by
  have p (i : B) : ∀ᶠ y in 𝓝 x, y ∈ levelSet S → S.free i=false →
      applyRows S.chart.rows (chart x y) i = applyRows S.chart.rows (chart x x) i := by
    have a : ContinuousAt (fun y => lambda (applyRows S.chart.rows (chart x y) i)) x := by
      have k := (applyRows S.chart.rows).continuous.continuousAt.comp ((chart x).continuousAt (central x))
      have z := (continuous_apply i).continuousAt.comp k
      exact (show Continuous lambda by unfold lambda;fun_prop).continuousAt.comp z
    filter_upwards [a.eventually (fixedNearby _),(chart x).open_source.mem_nhds (central x)]
      with y hy k e t
    have r := (onLevel S (chart x y)).mp (by rw [returns k];exact e)
    apply (Function.LeftInverse.injective lambdaLeft)
    exact hy ((r i t).trans (h i t).symm)
  filter_upwards [Filter.eventually_all.mpr p] with y hy e
  exact fun i h => hy i e h

end
end KSOuter.Atlas