import KSFullSixteen

namespace KSTorus
open KSClifford KSEnergy KSFull
open scoped Matrix Manifold ContDiff
noncomputable section

/-- Q acts from the source's covectors to the comparison's covectors.
Accordingly the genuine map of tori goes in the opposite direction. -/
def comparison (U P : M32) (w : FourWord) :=
  polarized U ∧ polarized P ∧
  ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ ∃ Z W : KSClifford.Mat ℤ C,
    Q Z = (r:ℚ) • actual.operator w ∧
    (∀ x, induce Z (induce W x) = (r*s) • x) ∧
    (∀ x, induce W (induce Z x) = (r*s) • x) ∧
    Isogeny U P W ∧
    (r:ℚ)^4 * actual.multiplier w^2 ≠ 0 ∧
    scales (Q Z) ((r:ℚ)^4 * actual.multiplier w^2) targetQ ∧
    ∃ i : Isogeny P U Z, ∀ x y z t : P.Space,
      U.four (zL ℝ) (P.linearLift U i.linear x) (P.linearLift U i.linear y)
        (P.linearLift U i.linear z) (P.linearLift U i.linear t) =
      ((r:ℝ)^4 * (actual.multiplier w:ℝ)^2) * P.four (zL ℝ) x y z t

theorem compare {d : ℚ} {x y : Fin 8 → ℝ} (hx : vDot ℝ d x x = 1)
    (hy : vDot ℝ d y y = 1) (h : vDot ℝ d x y = 0)
    {w : FourWord} {u v : VR} {n : VQ} (e : polarLink d x y w u v n) :
    comparison (origin x y hx hy h) (endMark u v e.1.1) w := by
  let P := endMark u v e.1.1
  let U := origin x y hx hy h
  obtain ⟨_,_,hu,m,eq,_,a,b,h1,h2,_⟩ := e
  obtain ⟨r,s,hr,hs,Z,W,hz,i,j,ij,ji⟩ := polarPair P U hu eq
  obtain ⟨q,k⟩ := clearedQuartic w hz
  exact ⟨sixteen U (H:=a) h1,sixteen P (H:=b) h2,r,s,hr,hs,Z,W,hz,ij,ji,j,
     mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hr.ne')) (pow_ne_zero _ m),
     q,i,P.pullFour i k⟩

theorem analyticPairs {d : ℚ} (hd : 0 < d) (x y : Fin 8 → ℝ) (hx : vDot ℝ d x x = 1)
    (hy : vDot ℝ d y y = 1) (h : vDot ℝ d x y = 0) :
    ∃ w u v n, ∃ e : polarLink d x y w u v n,
      comparison (origin x y hx hy h) (endMark u v e.1.1) w := by
  obtain ⟨w,u,v,n,_,e,_⟩ := transfer hd x y hx hy h (fun _ _ _ => True) polarNeighborhood
  exact ⟨w,u,v,n,e,compare hx hy h e⟩

end
end KSTorus
