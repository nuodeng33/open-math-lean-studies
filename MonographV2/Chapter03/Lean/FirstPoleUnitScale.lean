import FirstPoleSystem

/-! The odd scale equals the actual pencil parameter at every low pole.
This allows division by the pencil parameter in all four odd columns. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {K Γ : Type} [Field K] [CharZero K] [Algebra PencilField K]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

omit [CharZero K] [Algebra PencilField K] in
theorem tiny_factor {u : Γ} (hu : 0 < u) {s z : K}
    (hs : 1 < v s) (hz : v (s*z) ≤ u) : v z < u := by
  rw [map_mul] at hz
  by_contra! h
  exact (not_lt_of_ge hz) ((lt_mul_of_one_lt_left hu hs).trans_le
    (mul_le_mul_of_nonneg_left h zero_le))

theorem oddScale_eq (hc : CenteredAtZero v) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded v (highCoeffs x.val)) (h4 : v ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size v (origInput x.val).s (origInput x.val).r) :
    oddScale v x = v (parameter K) := by
  let w := origInput x.val
  let Y := AffineB.F x.val
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let u := oddScale v x
  have htau : v (parameter K)≤u := (le_max_left _ _).trans (le_max_left _ _)
  refine le_antisymm ?_ htau
  by_contra! small
  have hu := oddScale_pos v x
  have three : v 3=1 := by simpa using hc.integer_unit 3 (by decide)
  have hY : Y%ₘT+T*P+T*T*V=Y := v_decompose Y T
  have hy : Centered Y 32 := AffineB.F_top _
  have ok : SectionOK Y w T := sectionT_ok hy w
  have hT : T=L+V*W := (modByMonic_add_div _ _).symm
  have hV : Centered V 8 := v_top hy ok.cent
  have hW : Centered W 4 := w_top hy ok.cent
  have hL : L.natDegree≤6 :=
    degree_drop_of_coeff (show L.natDegree ≤ 7 from Nat.le_of_lt_succ (l_bound hy ok.cent))
      ok.L7 (by decide)
  have hP : P.natDegree≤11 := Nat.le_of_lt_succ (p_bound ok.cent)
  have hO : (Y%ₘT).natDegree ≤11 :=
    Nat.le_of_lt_succ (rem_bound ok.cent.monic ok.cent.degree (by decide))
  have hs := (displacements hc x ht h4 pole).1
  obtain ⟨hl,_,hg,hj⟩ := projected_columns hc x ht h4 pole
  obtain ⟨_,t0,v0,p0,w0,_,_⟩ := scaled_divisions hc x ht
  have hy' (j : ℕ) (hj : j%2=1) : v (Y.coeff j)<u :=
    ((target_grade v (v (parameter K)) hc x le_rfl j).2 hj).trans_lt small
  have bg : v w.g<u := tiny_factor hu hs hg
  have bg' : v (L.coeff 5)<u := by rw [show L.coeff 5=w.g from ok.L5]; exact bg
  obtain ⟨a,b⟩ := reverse_nine hu three T V W L P (Y%ₘT) Y hT hY ok.cent hV hW
    hL hP hO t0 v0 w0 p0 hy' (tiny_factor hu hs hl) bg' (tiny_factor hu hs hj)
  rw [ok.b] at a
  have q : oddScale v x < u := max_lt (max_lt small a) (max_lt bg b)
  exact (lt_irrefl u) q

theorem exact_odd_columns (hc : CenteredAtZero v) (x : AffineB.Fiber (target K dst₁))
    (ht : Six.bounded v (highCoeffs x.val)) (h4 : v ((AffineB.twelfth x.val).coeff 4)≤1)
    (pole : 1 < size v (origInput x.val).s (origInput x.val).r) :
    let w := origInput x.val
    let Y := AffineB.F x.val
    let T := sectionT Y w
    let e := (pOf Y T).coeff 11
    let τ := parameter K
    v (w.s*(wOf Y T).coeff 1/τ)≤1 ∧ v (w.s*w.f)≤1 ∧
      v (w.s*w.g/τ)≤1 ∧ v (w.s*((lOf Y T).coeff 3-e)/τ)≤1 ∧
      v (w.r/τ)≤1 ∧ v w.f<1 := by
  have hs := (displacements hc x ht h4 pole).1
  have z := oddScale_eq hc x ht h4 pole
  obtain ⟨a,b,c,d⟩ := projected_columns hc x ht h4 pole
  have e := (scaled_displacements hc x ht h4 pole).1
  have sc {y : K} (hy : v y≤oddScale v x) : v (y/parameter K)≤1 := by
    rw [map_div₀]
    exact (div_le_one₀ (pos_of_ne_zero (v.ne_zero_iff.mpr (parameter_ne K)))).mpr (hy.trans_eq z)
  exact ⟨sc a,b,sc c,sc d,sc e,tiny_factor zero_lt_one hs b⟩

#print axioms tiny_factor
#print axioms oddScale_eq
#print axioms exact_odd_columns
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
