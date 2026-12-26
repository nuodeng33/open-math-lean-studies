import LowGate4
import FourChartOpen
namespace MF01.General
open Polynomial Filter
open scoped Topology
open MF01.FourBoundary
noncomputable section

def lowAlpha (F:P) (m:ℕ) : ℝ :=
  let F3 := recoverAt m F 3
  F3.coeff 3-F3.coeff 6*F3.coeff 5/2

def lowData (F:P) (m:ℕ) : Four :=
  let F3 := recoverAt m F 3
  let R4 := recoverAt m F 4-F3^2
  (lowAlpha F m,R4.coeff 6,R4.coeff 5,R4.coeff 3-(F3.coeff 6*R4.coeff 5+F3.coeff 5*R4.coeff 6)/2)

def lowRaw (u d : ℕ→ℕ→ℝ) : Five :=
  (lowS d,lowT d,fourthE d,fourthF u d,fourthG u d)

theorem lowData_exact (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (hf:topPlus u d m F) (hm:4≤m) :
    lowData F m=chart (lowRaw u d) := by
  obtain ⟨_,h6,h5,_⟩ := gate3_coefficients u d m F hf (by omega)
  obtain ⟨_,hv,hw,hz⟩ := gate4_coefficients u d m F hf hm
  have ha := gate3_alpha u d m F hf (by omega)
  unfold lowData lowAlpha
  dsimp only at hv hw hz ha ⊢
  rw [ha,h6,h5,hz,hv,hw]
  rfl

theorem lowData_delta_nonnegative (m:ℕ) (F:P) (hm:4≤m)
    (h:∃ u d, topPlus u d m F) : 0≤delta (quadInput (lowData F m)) := by
  obtain ⟨u,d,hf⟩ := h
  rw [lowData_exact u d m F hf hm]
  exact chart_delta_nonnegative _

variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
theorem lowAlpha_smooth {F:P₀→P} (hF:CoeffSmooth F) (m:ℕ) :
    ContDiff ℝ 1 (fun p=>lowAlpha (F p) m) := by
  have H := recoverAt_smooth hF m 3
  exact (H 3).sub (((H 6).mul (H 5)).div_const 2)

theorem lowData_smooth {F:P₀→P} (hF:CoeffSmooth F) (m:ℕ) :
    ContDiff ℝ 1 (fun p=>lowData (F p) m) := by
  have h3 := recoverAt_smooth hF m 3
  have hR := coeffSmooth_sub (recoverAt_smooth hF m 4) (coeffSmooth_pow h3 2)
  exact (lowAlpha_smooth hF m).prodMk ((hR 6).prodMk ((hR 5).prodMk
    ((hR 3).sub (((h3 6).mul (hR 5)).add ((h3 5).mul (hR 6)) |>.div_const 2))))

/-- m=3: global continuous product section including the origin st=0. -/
theorem low3_section {F:P₀→P} (hF:CoeffSmooth F) (m:ℕ) (hm:3≤m)
    (p:P₀) (u d:ℕ→ℕ→ℝ) (hf:topPlus u d m (F p)) :
    ∃ r:P₀→ℝ×ℝ, Continuous r ∧ r p=(lowS d,lowT d) ∧
      ∀ q,-2*(r q).1*(r q).2=lowAlpha (F q) m := by
  refine ⟨fun q=>prodSection (lowS d) (lowT d) (lowAlpha (F q) m),
    (prodSection_continuous _ _).comp (lowAlpha_smooth hF m).continuous,?_,?_⟩
  · have h := gate3_alpha u d m (F p) hf hm
    change lowAlpha (F p) m=-2*lowS d*lowT d at h
    dsimp only
    rw [h,prodSection_base]
  · exact fun q=>prodSection_right _ _ _

/-- m≥4: reuse the verified real quadratic local root, including
α=0 and Δ=0, and the exact product local section. Every attainable
nearby output has nonnegative discriminant even if its lift has e₄=0. -/
theorem low4_section {F:P₀→P} (hF:CoeffSmooth F) (m:ℕ) (hm:4≤m)
    (p:P₀) (u d:ℕ→ℕ→ℝ) (hf:topPlus u d m (F p))
    (hg:chartGood (lowRaw u d)) :
    ∃ r:P₀→Five, ContinuousAt r p ∧ r p=lowRaw u d ∧
      ∀ᶠ q in 𝓝 p, (∃ u' d',topPlus u' d' m (F q)) → chart (r q)=lowData (F q) m := by
  obtain ⟨r,hr,hbase,hev⟩ := chart_local_section (lowRaw u d) hg
  have he := lowData_exact u d m (F p) hf hm
  have hcont := (lowData_smooth hF m).continuous
  refine ⟨fun q=>r (lowData (F q) m), ?_,?_ ,?_⟩
  · rw [← he] at hr
    exact ContinuousAt.comp (f := fun q=>lowData (F q) m) hr hcont.continuousAt
  · dsimp only
    rw [he,hbase]
  · rw [← he] at hev
    have H := hcont.continuousAt.eventually hev
    filter_upwards [H] with q hq hq'
    exact hq (lowData_delta_nonnegative m (F q) hm hq')

#print axioms low3_section
#print axioms low4_section
end
end MF01.General
