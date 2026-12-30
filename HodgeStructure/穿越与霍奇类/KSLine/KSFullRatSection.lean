import KSFullRatOffset

namespace KSGram
open KSFull KSClifford KSTorus Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section
variable {P : M32} {Z : KSFull.Mat}

def localSection (h : atPoint P (overR Z)) (s : ∀ x, (holLine h).Fiber x)
    (i : Base) (x : Base) : ℂ :=
  ((holLine h).localTriv i ⟨x,s x⟩).2

def lifted (h : atPoint P (overR Z)) (s : ∀ x, (holLine h).Fiber x)
    (z : P.Space) : ℂ :=
  localSection h s (P.exp z) (P.exp z) / factor P Z (offset P (P.exp z) z) z

theorem localLaw (h : atPoint P (overR Z)) (s : ∀ x, (holLine h).Fiber x)
    (i j : Base) {x : Base} (t : x ∈ overlap P i j) :
    localSection h s j x =
      factor P Z (shift P i j x) (P.chart i x) * localSection h s i x := by
  exact (transitive h x i j ⟨P.source x,t.1⟩ t.2 (s x)).symm

theorem localCont (h : atPoint P (overR Z)) (s : ∀ x, (holLine h).Fiber x)
    (c : Continuous (fun x => (⟨x,s x⟩ : (holLine h).TotalSpace)))
    (i : Base) {x : Base} (t : x ∈ (P.chart i).source) : ContinuousAt (localSection h s i) x := by
  have e : (⟨x,s x⟩ : (holLine h).TotalSpace) ∈ ((holLine h).localTriv i).source := t
  exact (((holLine h).localTriv i).continuousAt e).snd.comp (f:=fun y => (⟨y,s y⟩ : (holLine h).TotalSpace)) (c.continuousAt (x:=x))

theorem localLifted (h : atPoint P (overR Z)) (s : ∀ x, (holLine h).Fiber x)
    (i : Base) {z : P.Space} (t : P.exp z ∈ (P.chart i).source) :
    lifted h s z = localSection h s i (P.exp z) / factor P Z (offset P i z) z := by
  have a : P.exp z ∈ overlap P i (P.exp z) := ⟨t,P.source _⟩
  have k := factorNonzero P Z (shift P i (P.exp z) (P.exp z)) (z+deck P (offset P i z))
  rw [lifted,localLaw h s i _ a,←offsetShift P i _ a,←factorLaw h,←offsetAt P i t,
     mul_div_mul_left _ _ k]

theorem contLifted (h : atPoint P (overR Z)) (s : ∀ x, (holLine h).Fiber x)
    (c : Continuous (fun x => (⟨x,s x⟩ : (holLine h).TotalSpace))) :
    Continuous (lifted h s) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let i := P.exp z
  have e : P.exp z ∈ (P.chart i).source := P.source _
  have a := (localCont h s c i e).comp (P.expContinuous.continuousAt (x:=z))
  have b := (factorAnalytic P Z (offset P i z)).continuous.continuousAt (x:=z)
  apply (a.div b (factorNonzero _ _ _ _)).congr_of_eventuallyEq
  filter_upwards [offsetLocal P i e,P.expContinuous.continuousAt.preimage_mem_nhds
      ((P.chart i).open_source.mem_nhds e)] with x hx d
  rw [localLifted h s i d,hx]
  rfl

theorem liftedAct (h : atPoint P (overR Z)) (s : ∀ x, (holLine h).Fiber x)
    (z : P.Space) (a : Lattice) :
    lifted h s (z+deck P a) = factor P Z a z * lifted h s z := by
  let i := P.exp z
  have e : P.exp z ∈ (P.chart i).source := P.source _
  have k : P.exp (z+deck P a) ∈ (P.chart i).source := by rwa [deckTrivial]
  rw [localLifted h s i k,localLifted h s i e,deckTrivial,←offsetDeck P i e a,←factorLaw h]
  have p := factorNonzero P Z a z
  have q := factorNonzero P Z (offset P i (z+deck P a)) (z+deck P a)
  field_simp

theorem lineNontrivial (h : atPoint P (overR Z)) (nz : Z ≠ 0)
    (s : ∀ x, (holLine h).Fiber x)
    (c : Continuous (fun x => (⟨x,s x⟩ : (holLine h).TotalSpace))) :
    ∃ x, s x = 0 := by
  by_contra! b
  apply nz
  apply noPeriodChange h (contLifted h s c) _ (liftedAct h s)
  intro z
  apply div_ne_zero _ (factorNonzero _ _ _ _)
  have k : localSection h s (P.exp z) (P.exp z) = s (P.exp z) :=
    reflexive P Z (P.exp z) (P.source _) (s _)
  rw [k]
  exact b _

end
end KSGram
