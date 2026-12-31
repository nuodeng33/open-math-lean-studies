import TrianglePeak

noncomputable section

namespace TriangleReturn

open Finset
open scoped RealInnerProductSpace

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype J]

variable [DecidableEq I]

theorem fromAxes_val (t : Tri E) (b : OrthonormalBasis (Option (Option I)) ℝ E)
    (y : E) (a : ℝ) (c : I → ℝ) (ht : Symmetric t) (hy : Top t y) (hb : b none=y)
    (hs : ∀ i, |c i| ≤ |a|)
    (he : ∀ i j, t y (b (some i)) (b (some j))=diag (adjoin a c) i j) :
    (fromAxes t b y a c ht hy hb hs).val=coords t b := by
  funext i j k
  have h₂ (i j : Option I) : t (b (some i)) y (b (some j)) = diag (adjoin a c) i j :=
    (ht.front ..).trans (he i j)
  have h₃ (i j : Option I) : t (b (some i)) (b (some j)) y = diag (adjoin a c) i j :=
    (ht.back ..).trans (h₂ i j)
  have h₁ (i : Option I) : t y (b (some i)) y = t (b (some i)) y y := ht.front ..
  have h₀ (i : Option I) : t y y (b (some i)) = t (b (some i)) y y :=
    (ht.back ..).trans (h₁ i)
  cases i <;> cases j <;> cases k <;>
    simp only [Peak.val, Peak.base, fromAxes,coords,hb,hy.2.1,h₂,h₃,h₁,h₀,he,column]
  rename_i i j k
  cases i <;> cases j <;> cases k <;> simp only [resid]
  all_goals first
    | exact ht.front ..
    | exact ht.back ..
    | exact (ht.front ..).trans (ht.back ..)
    | exact (ht.back ..).trans (ht.front ..)

theorem applyChart {t : Tri E} (ht : Symmetric t) {y : E} (hy : Top t y)
    (b : OrthonormalBasis (Option I) ℝ E) (c : I → ℝ) (hb : b none=y)
    (he : ∀ i j, t y (b (some i)) (b (some j))=diag c i j)
    (hz : graph (coords t b)=0) :
    4 ≤ energy (coords t b) ∧ (energy (coords t b)=4 →
      ∃ (z : I) (d : OrthonormalBasis (Option (Option {k // k ≠ z})) ℝ E),
        d none = y ∧ coords t d = triangle _) := by
  classical
  cases isEmpty_or_nonempty I with
  | inl hempty =>
    have hh := noEmpty t b hb hy.2.1
    rw [hz,Pi.zero_apply] at hh
    exact (zero_ne_one hh).elim
  | inr hne =>
    obtain ⟨z,_,hm⟩ := exists_max_image univ (fun i => |c i|) univ_nonempty
    obtain ⟨d,hd,hd'⟩ := chooseAxis t b c hb he z
    have hs (i : {k // k ≠ z}) := hm i (mem_univ _)
    have eq := fromAxes_val t d y (c z) (fun i => c i) ht hy hd hs hd'
    have hs' := (fromAxes t d y (c z) (fun i => c i) ht hy hd hs).sharp (by rw [eq];exact zeroOtherBasis t b d hz)
    rw [eq] at hs'
    rw [energyBasis t b d]
    exact ⟨hs'.1, fun hh => ⟨z,d,hd,hs'.2.mp hh⟩⟩

end TriangleReturn
