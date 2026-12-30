import KSFullHeightFilter

namespace KSHeight
open KSSeed KSOuter KSDegree Finset Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOuter.Atlas

variable {I B : Type*} [Fintype B] [DecidableEq B]

def fixed (S : Shape I B) (c : B → ℤ) : Prop :=
  ∀ i, S.free i = false → coeff (S.chart.rows i) c = 0

theorem along (S : Shape I B) (c : B → ℤ) (p : fixed S c) (t : Ambient B) (z : Pair) :
    S.onSupport t (Data.tracePoint t c z) := by
  intro i h
  rw [Data.tracePoint,add_sub_cancel_left]
  change line (S.chart.rows i) (KSOuter.column c z) = 0
  rw [lineColumn,p i h,Int.cast_zero,zero_smul]

def align (S : Shape I B) (c : B → ℤ) : Pair →L[ℂ] Ambient B :=
  (S.chart.n:ℂ)⁻¹ • (applyRows S.chart.rows).comp (KSOuter.column c)

theorem writes (S : Shape I B) (c : B → ℤ) (p : fixed S c) (t : Ambient B) (z : Pair) :
    S.parameter t (align S c z) = Data.tracePoint t c z := by
  have v : S.mask (align S c z) = align S c z := by
    funext i
    by_cases h : S.free i
    · simp [Shape.mask,h]
    have e : applyRows S.chart.rows (KSOuter.column c z) i = 0 := by
      change line (S.chart.rows i) (KSOuter.column c z) = 0
      rw [lineColumn,p i (Bool.eq_false_of_not_eq_true h),Int.cast_zero,zero_smul]
    simp [Shape.mask,h,align,e]
  have m : (S.chart.n:ℂ) ≠ 0 := by exact_mod_cast S.chart.hn.ne'
  rw [Shape.parameter,v]
  change t + applyRows S.chart.reverse ((S.chart.n:ℂ)⁻¹ •
      applyRows S.chart.rows (KSOuter.column c z)) = t + KSOuter.column c z
  rw [map_smul,S.chart.left,inv_smul_smul₀ m]

theorem lineIn (S : Shape I B) (c : B → ℤ) (p : fixed S c) (t : Ambient B) (z : Pair) :
    project (Data.tracePoint t c z) ∈ leaf S t :=
  onLeaf S t _ (along S c p t z)

theorem originIn (S : Shape I B) (t : Ambient B) :
    project t ∈ leaf S t := by
  apply onLeaf
  intro _ _
  rw [sub_self,map_zero]
  rfl

theorem nextTo (S : Shape I B) (t : Ambient B) (ht : levelAt S t)
    (c : B → ℤ) (p : ∀ z, project (Data.tracePoint t c z) ∈ levelSet S) :
    fixed S c := by
  intro i h
  let r := coeff (S.chart.rows i) c
  let f := fun z => lambda (applyRows S.chart.rows (Data.tracePoint t c z) i)
  have a : Continuous f := by
    have k : Continuous (Data.tracePoint t c) :=
      continuous_const.add (KSOuter.column c).continuous
    exact (show Continuous lambda by unfold lambda;fun_prop).comp
      ((continuous_apply i).comp ((applyRows S.chart.rows).continuous.comp k))
  have v : Data.tracePoint t c 0 = t := by rw [Data.tracePoint,map_zero,add_zero]
  have k : ∀ᶠ z in 𝓝 (0:Pair), (r:ℂ) • z = 0 := by
    filter_upwards [a.continuousAt.eventually (fixedNearby (f 0))] with z he
    have e : quotient (f z) = 0 := ((onLevel _ _).mp (p z)) i h
    have b : quotient (f 0) = 0 := by unfold f;rw [v];exact ht i h
    have q := Function.LeftInverse.injective lambdaLeft (he (e.trans b.symm))
    rw [v,Data.tracePoint,map_add,Pi.add_apply,add_eq_left] at q
    change line (S.chart.rows i) (KSOuter.column c z) = 0 at q
    rwa [lineColumn] at q
  by_contra u
  have ru : (r:ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 from u)
  have b := (k.filter_mono nhdsWithin_le_nhds).and
     (eventually_mem_nhdsWithin (a:=(0:Pair)) (s:={0}ᶜ))
  obtain ⟨z,e,ne⟩ := b.exists
  exact ne ((smul_eq_zero.mp e).resolve_left ru)

end
end KSHeight