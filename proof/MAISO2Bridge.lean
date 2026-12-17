module

public import MAISO2BridgeMargin
public import MAISO2Propagation

@[expose] public section

/-! Two full endpoint families legal along line segments pointing to
the *same* policy at time one; only the near ends must be admissible. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}

variable {r : ℝ}

def holdsPair (x y a c p δ : ℝ) :=
  scalarRegret (a*x+c) p ≤ δ ∧ scalarRegret (a*y+c) p ≤ δ

theorem extend_regret {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (hu : t ≤ δ-r) (hx : |x| ≤ 1) (h : scalarRegret x p ≤ r) :
    scalarRegret x ((1-t)*p+t*q) ≤ δ := by
  have he : |p-q| ≤ 1 := abs_le.mpr ⟨by linarith [hp.1,hq.2],by linarith [hp.2,hq.1]⟩
  have hl : (p-q)*x ≤ 1 := (le_abs_self _).trans (by
    rw [abs_mul];exact (mul_le_mul he hx (abs_nonneg _) zero_le_one).trans (by norm_num))
  unfold scalarRegret at h ⊢
  linarith [mul_le_mul_of_nonneg_left hl ht]

theorem extend_pair {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (hu : t ≤ δ-r) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hac : |a|+|c| ≤ 1) (h : holdsPair x y a c p r) :
    holdsPair x y a c ((1-t)*p+t*q) δ := by
  have hb {w : ℝ} (hw : |w| ≤ 1) : |a*w+c| ≤ 1 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith [mul_le_of_le_one_right (abs_nonneg a) hw]
  exact ⟨extend_regret hp hq ht hu (hb hx) h.1,extend_regret hp hq ht hu (hb hy) h.2⟩

theorem bridge_at (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x ≤ y) (hs : 0 ≤ x+y)
    (hf : Fits x y δ) (hd : 0 ≤ δ) (hr : 0 ≤ r) (hg : -x*y ≤ r*(y-x))
    (hac : |a|+|c| ≤ 1) :
    ∃ p q w : Coin, ∀ t ∈ Icc (0:ℝ) (δ-r),
      holdsPair x y a c ((1-t)*p+t*w) δ ∧ holdsPair (-y) (-x) a c ((1-t)*q+t*w) δ := by
  rcases le_total 0 (a*c) with ht|ht
  · obtain ⟨p,hp,hl,hu⟩ := relaxed_pair hr hg hxy hs hac ht
    obtain ⟨q,hq,hq1,hq2⟩ := sharing (neg_le_neg hxy) hd (fits_reflect hf) hac
    refine ⟨⟨p,hp⟩,⟨q,hq⟩,⟨q,hq⟩,?_⟩
    intro t ht'
    refine ⟨extend_pair hp hq ht'.1 ht'.2 hx hy hac ⟨hl,hu⟩,?_⟩
    change holdsPair _ _ _ _ ((1-t)*q+t*q) _
    rw [show (1-t)*q+t*q=q by ring]
    exact ⟨hq1,hq2⟩
  · obtain ⟨p,hp,hl,hu⟩ := sharing hxy hd hf hac
    obtain ⟨q,hq,h1,h2⟩ := relaxed_pair hr hg hxy hs
      (show |-a|+|c| ≤ 1 by simpa using hac) (by linarith)
    have hq' : holdsPair (-y) (-x) a c q r := by
      unfold holdsPair
      rw [mul_neg,mul_neg,←neg_mul,←neg_mul]
      exact ⟨h2,h1⟩
    refine ⟨⟨p,hp⟩,⟨q,hq⟩,⟨p,hp⟩,?_⟩
    intro t ht'
    refine ⟨?_,extend_pair hq hp ht'.1 ht'.2 (by simpa using hy) (by simpa using hx) hac hq'⟩
    change holdsPair _ _ _ _ ((1-t)*p+t*p) _
    rw [show (1-t)*p+t*p=p by ring]
    exact ⟨hl,hu⟩

#print axioms bridge_at

abbrev Trials := Ask (Fin 4) ScalarRows

def pairLegal (π : Policy Trials) (x y δ : ℝ) :=
  ∀ q : tasks (Fin 4), holdsPair x y (slope q.val) (shift q.val) (π ⟨(),q,()⟩) δ

theorem bridge (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : x ≤ y) (hs : 0 ≤ x+y)
    (hf : Fits x y δ) (hd : 0 ≤ δ) (hr : 0 ≤ r) (hrd : r < δ) (hg : -x*y ≤ r*(y-x)) :
    ∃ J : ℕ, 0 < J ∧ ∃ π σ τ : Policy Trials, ∀ t, ∀ ht : t ∈ Icc (0:ℝ) 1, t ≤ 1/J →
      pairLegal (interpolate π τ ht) x y δ ∧ pairLegal (interpolate σ τ ht) (-y) (-x) δ := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (1/(δ-r))
  have hJ' : 0 < J := by exact_mod_cast (lt_trans (one_div_pos.mpr (sub_pos.mpr hrd)) hJ)
  choose p q w hw using fun t : tasks (Fin 4) =>
    bridge_at hx hy hxy hs hf hd hr hg (range_bound t.property.1)
  refine ⟨J,hJ',fun z => p z.2.1,fun z => q z.2.1,fun z => w z.2.1,?_⟩
  intro t ht ht'
  have hu : t ≤ δ-r := ht'.trans ((div_le_iff₀ (by positivity : 0 < (J:ℝ))).mpr (by
    linarith [(div_lt_iff₀ (sub_pos.mpr hrd)).mp hJ]))
  exact ⟨fun q => (hw q t ⟨ht.1,hu⟩).1,fun q => (hw q t ⟨ht.1,hu⟩).2⟩

#print axioms bridge

end
end MAIS.O2.Scalar
