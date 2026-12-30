import KSFullRatSection

namespace KSGram
open KSFull KSClifford KSTorus
open scoped Matrix Manifold ContDiff
noncomputable section
variable {P : M32} {Z : KSFull.Mat}

/-- The lattice pairing measured by the alternating logarithmic increments. -/
def periodMatrix (P : M32) (Z : KSFull.Mat) : M ℝ :=
  Matrix.of fun i j =>
    let a := unitCoord i
    let b := unitCoord j
    (exponent P Z b (deck P a) + exponent P Z a 0 -
      (exponent P Z a (deck P b) + exponent P Z b 0)).re

theorem periodEntry (h : atPoint P (overR Z)) (i j : C) :
    periodMatrix P Z i j = (Z i j:ℝ) := by
  have a := alternatingDelta h (unitCoord i) (unitCoord j) 0
  rw [zero_add,zero_add,cupPair h.1,cupOnUnit h.1] at a
  rw [periodMatrix,Matrix.of_apply]
  exact congrArg Complex.re a

theorem recovers (h : atPoint P (overR Z)) : periodMatrix P Z = overR Z := by
  ext i j
  rw [periodEntry h,intEntry]

def descends (P : M32) (Z : KSFull.Mat) :=
  ∃ h : atPoint P (overR Z),
    ContMDiffVectorBundle ω ℂ (holLine h).Fiber 𝓘(ℂ,P.Space) ∧
    (∀ x, Module.finrank ℂ ((holLine h).Fiber x) = 1) ∧
    (∀ i j x t, (holLine h).coordChange i j x t =
      Complex.exp (exponent P Z (shift P i j x) (P.chart i x) * omega2) * t) ∧
    (∀ i j k x, x ∈ overlap P i j → x ∈ (P.chart k).source →
      exponent P Z (shift P j k x) (P.chart j x) +
      exponent P Z (shift P i j x) (P.chart i x) -
      exponent P Z (shift P i k x) (P.chart i x) =
        -(cup Z (shift P j k x) (shift P i j x):ℂ)) ∧
    (Z ≠ 0 → ∀ s : ∀ x, (holLine h).Fiber x,
      Continuous (fun x => (⟨x,s x⟩ : (holLine h).TotalSpace)) → ∃ x, s x = 0) ∧
    periodMatrix P Z = overR Z ∧
    Pure₂ (CX P.J) (CX (periodMatrix P Z)) ∧
    (∀ a b, ∃ n : ℤ, read₂ (periodMatrix P Z) (lattice a) (lattice b) = (n:ℝ))

theorem tripleOverlap (h : atPoint P (overR Z)) (i j k x : Base)
    (a : x ∈ overlap P i j) (b : x ∈ (P.chart k).source) :
    exponent P Z (shift P j k x) (P.chart j x) +
      exponent P Z (shift P i j x) (P.chart i x) -
      exponent P Z (shift P i k x) (P.chart i x) =
        -(cup Z (shift P j k x) (shift P i j x):ℂ) := by
  have p := exponentDelta h (shift P j k x) (shift P i j x) (P.chart i x)
  rw [shiftChart P i j a,add_sub_cancel,add_comm (shift P j k x),shiftPlus P i j k a b] at p
  rw [p,sub_right_comm,sub_self,zero_sub]

theorem descent (h : atPoint P (overR Z)) : descends P Z :=
  ⟨h,vector h,rankOneFiber h,transitionFormula h,tripleOverlap h,lineNontrivial h,
    recovers h,by rw [recovers h]; exact h.type,by rw [recovers h]; exact tensorIntegral ⟨Z,rfl⟩⟩

def lineProduct (P : M32) (c : ℚ → Prop) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (F : I → KSFull.Mat) (w : I → ℚ),
    (∀ i, descends P (F i) ∧ c (w i)) ∧ (∃ i, F i ≠ 0) ∧
    (∑ i, (w i:ℝ) • sq4 (periodMatrix P (F i))) = zL ℝ

theorem bySquares.toLines {c : ℚ → Prop} (q : bySquares (atPoint P) c) :
    lineProduct P c := by
  obtain ⟨I,inst,F,g,f,e⟩ := q
  choose Z r using fun i => (f i).2.1
  have t (i) : atPoint P (overR (Z i)) := by rw [←r]; exact (f i).1
  refine ⟨I,inst,Z,g,fun i => ⟨descent (t _),(f i).2.2⟩,?_,?_⟩
  · by_contra! h
    have p : sq4 (0:M ℝ) = 0 := by funext a b c d; simp [sq4]
    simp only [r,h,map_zero,p,smul_zero,Finset.sum_const_zero] at e
    have v := firstEntry
    rw [←e] at v
    change (0:ℝ) = -33792 at v
    norm_num at v
  simp only [fun i => recovers (t i)]
  simpa only [r] using e

end
end KSGram
