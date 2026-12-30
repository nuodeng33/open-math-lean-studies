import KSFullRatCharacter

namespace KSGram
open KSFull KSClifford KSTorus
open scoped Matrix
noncomputable section

variable {u v w : V6}

theorem Ortho.lines (o : Ortho u v) (a : QRay u) (b : QRay v)
    {x y : VR} (f : (fibre ℝ).orthonormal x y)
    (i : tail6 x ∈ pairSpace u v) (j : tail6 y ∈ pairSpace u v) :
    lineProduct (endMark x y f) (fun r => 0 < r) :=
  bySquares.toLines (bySquares.weaken (o.overIntegral a b) (fun _ t => t.atPoint f i j))

theorem Triple.lines (t : Triple u v w) (a : QRay u) (b : QRay v) (d : QRay w)
    {x y : VR} (f : (fibre ℝ).orthonormal x y) (r : x 0 = 0) (s : y 0 = 0)
    (i : tail6 x ∈ triSpace u v w) (j : tail6 y ∈ triSpace u v w) :
    lineProduct (endMark x y f) (fun _ => True) :=
  bySquares.toLines (bySquares.weaken (t.fixedIntegral a b d) (fun _ k => k.atPoint f r s i j))

theorem specialCenter :
    lineProduct (endMark cp cq centerFrame.1) (fun r => 0 < r) :=
  chosen.toTriple.toOrtho.lines qLine qBasis.1 centerFrame.1
    (by rw [zeros.1]; exact Submodule.zero_mem _) (by rw [zeros.2.1]; exact Submodule.zero_mem _)

theorem specialDOne {x y : Fin 8 → ℝ} (hx : vDot ℝ 1 x x = 1)
    (hy : vDot ℝ 1 y y = 1) (h : vDot ℝ 1 x y = 0)
    (t : Triple u v w) (a : QRay u) (b : QRay v) (d : QRay w)
    (i : tail6 (includeV ℝ 1 x) ∈ triSpace u v w)
    (j : tail6 (includeV ℝ 1 y) ∈ triSpace u v w) :
    polarized (origin x y hx hy h) ∧ lineProduct (origin x y hx hy h) (fun _ => True) :=
  ⟨allPeriods (by norm_num : (0:ℚ)<1) _ _ hx hy h,t.lines a b d (starting 1 x y hx hy h).1
     (firstZero _) (firstZero _) i j⟩

end
end KSGram
