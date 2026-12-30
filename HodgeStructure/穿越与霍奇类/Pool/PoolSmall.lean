import PoolHull

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {D : Matrix ι ι ℤ}

theorem single_hull [Unique ι] (hd : 1 ≤ (toR D).det) :
    toR D ∈ convexHull ℝ (atoms ι) := by
  let z := D default default
  let a : ℝ := z
  have ha : 1 ≤ a := by
    rw [Matrix.det_unique] at hd
    exact hd
  have hp : 0 < a := by linarith
  have hb : 0 < a+1 := by linarith
  let u : ι → ℤ := fun _ => 1
  let v : ι → ℤ := fun _ => z
  have hu : u ≠ 0 := fun h => one_ne_zero (congrFun h default)
  have hv : v ≠ 0 := by
    intro h
    have h0 : z = 0 := congrFun h default
    exact hp.ne' (by simp [a,h0])
  have he : (a / (a+1)) • toR (outer u) + (1 / (a+1)) • toR (outer v) = toR D := by
    ext i j
    rw [Subsingleton.elim i default,Subsingleton.elim j default]
    rw [converted,converted,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,
      smul_eq_mul,smul_eq_mul,vecMulVec_apply,vecMulVec_apply]
    change a / (a+1) * ((1 : ℤ) * (1:ℤ) : ℝ) + 1 / (a+1) * (a*a) = a
    push_cast
    field_simp
    ring
  have es : a/(a+1) + 1/(a+1) = 1 := by rw [←add_div,div_self hb.ne']
  have h1 : toR (outer u) ∈ atoms ι := ⟨_,hu,rfl⟩
  have h2 : toR (outer v) ∈ atoms ι := ⟨_,hv,rfl⟩
  have h := (convex_convexHull ℝ (atoms ι))
    (subset_convexHull _ _ h1) (subset_convexHull _ _ h2)
    (div_nonneg hp.le hb.le) (div_nonneg zero_le_one hb.le) es
  rwa [he] at h

theorem integral_hull [Nonempty ι] (hp : (toR D).PosSemidef)
    (hd : 1 ≤ (toR D).det) : toR D ∈ convexHull ℝ (atoms ι) := by
  rcases subsingleton_or_nontrivial ι with hs|ht
  · let _ : Unique ι := uniqueOfSubsingleton (Classical.arbitrary ι)
    exact single_hull hd
  exact full_hull hp hd

end
end TestCost
