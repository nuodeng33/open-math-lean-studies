import KSFullSigmaOrbit

namespace KSDegree
open Complex KSSeed Filter Topology
open scoped Matrix
noncomputable section

theorem ratioEntire (w : Period → ℂ → Column)
    (e : ∀ a i, Differentiable ℂ (fun x => w a x i))
    (nz : ∀ v, ∃ a, w a v 1 ≠ 0)
    (same : ∀ a b v, (columns (w a v) (w b v)).det = 0) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ a z, f z * w a z 1 = w a z 0 := by
  choose pick k using nz
  let f := fun z => w (pick z) z 0 / w (pick z) z 1
  have h (a : Period) (z : ℂ) : f z * w a z 1 = w a z 0 := by
    have u := same (pick z) a z
    simp [columns,Matrix.det_fin_two] at u
    unfold f
    rw [div_mul_eq_mul_div,div_eq_iff (k z)]
    exact sub_eq_zero.mp u
  refine ⟨f,?_,h⟩
  intro z
  apply (((e (pick z) 0) z).div ((e (pick z) 1) z) (k z)).congr_of_eventuallyEq
  filter_upwards [(e (pick z) 1).continuous.continuousAt.eventually_ne (k z)] with t ht
  exact (eq_div_iff ht).mpr (h _ _)

theorem pathMove (j : Bool) (n : ℕ) (x v w : ℂ) (a : Period)
    (d : displacement a = (0,w)) :
    path j n x (v+w) = path j n x v + move n a := by
  rw [move,d]
  apply Prod.ext <;> simp [path,div_eq_mul_inv]
  ring

theorem pathAt (j : Bool) (n : ℕ) (hn : 0<n) (x v : ℂ) :
    (before j).matrix ((n:ℂ) • path j n x v) = (scaleU j n x,v) := by
  have q : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  change (toC (initial j)*(n*x),toC (initial j)*(n*x)+n*((v-scaleU j n x)/n)) = _
  rw [mul_div_cancel₀ _ q]
  change (scaleU j n x, scaleU j n x + (v-scaleU j n x)) = _
  rw [add_sub_cancel]

theorem pathReal (j : Bool) (n : ℕ) (x v : ℂ) :
    (before j).pull Y ((n:ℂ) • path j n x v) = 1 := by
  have r : (before j).indices Y = Y := by
    simp [before,change,integerShear,Y,act]
  rw [LatticeMap.pull,r]
  exact stepReal 0 1 _

theorem pathI (j : Bool) (n : ℕ) (hn : 0<n) (x v : ℂ) :
    (before j).pull YI ((n:ℂ) • path j n x v) = moveV (scaleU j n x) v := by
  have r : (before j).indices YI = YI := by
    simp [before,change,integerShear,YI,act]
  rw [LatticeMap.pull,r,pathAt _ _ hn]
  simp [YI,step,divide,phaseZero,phaseOne,ladderOne,moveV]

theorem stable (j : Bool) (n : ℕ) (hn : 0<n)
    (L : Line) (w : Pair → Column) (s : Vector (U j n hn) L w) (nw : ∃ z, w z ≠ 0) :
    2*(2*L.dx+L.dy) < (n:ℤ)^2 := by
  by_contra! p
  obtain ⟨x,hx,d⟩ := s.crosses nw p
  let v := fun a z => alternate (before j) n w a (path j n x z)
  have dv (a : Period) (i : Fin 2) : Differentiable ℂ (fun z => v a z i) := by
    have r : Differentiable ℂ (path j n x) := by unfold path;fun_prop
    exact differentiable_pi.mp ((alternateAnalytic (before j) n w s.entire a).comp r) i
  have eq (a b : Period) (z : ℂ) : (columns (v a z) (v b z)).det = 0 :=
    s.sameAxis p a b _
  obtain ⟨f,hf,t⟩ := ratioEntire v dv d eq
  apply hx
  apply noSingle _ f hf
  · intro z
    obtain ⟨a,ha⟩ := d z
    have h : v (a-Y) (z+1) = v a z := by
      unfold v
      rw [pathMove j n x z 1 Y dyMove.1,moved _ _ hn,pathReal,Matrix.one_mulVec]
    have u := t (a-Y) (z+1)
    rw [h,←t a z] at u
    exact mul_right_cancel₀ ha u
  intro z
  obtain ⟨a,ha⟩ := d z
  have h : v (a-YI) (z+I) = moveV (scaleU j n x) z *ᵥ v a z := by
    unfold v
    rw [pathMove j n x z I YI dyMove.2,moved _ _ hn,pathI _ _ hn]
  have u := t (a-YI) (z+I)
  rw [h] at u
  simp [moveV,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at u
  apply mul_right_cancel₀ (show v a z 1 ≠ 0 from ha)
  linear_combination u - t a z

end
end KSDegree