module

public import SignBudget.OptimalProgram
public import SignBudget.JetSeven

@[expose] public section

/-!
# A Chebyshev perturbation of the two-endpoint contact family

Only one coefficient will have to vary with the input gap.
The homogeneous Chebyshev polynomial below is polynomial even at h=0.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Set Filter Topology Polynomial
noncomputable section
namespace SignBudget.Four

def bump7 (h : ℝ) : Poly :=
  let Y := X^2-1+C h
  X*(Y^7 - C (7/4*h^2)*Y^5 + C (7/8*h^4)*Y^3 - C (7/64*h^6)*Y)

def shape7 (a h b : ℝ) : Poly := C a*Z + (C (-(1/429))*hermite + C b*bump7 h)

theorem shape7_zero (a b : ℝ) : shape7 a 0 b = C a*Z + remainder7 b 0 := by
  norm_num [shape7,bump7,remainder7]
  ring

theorem shape7_deg (a h b : ℝ) :
    (shape7 a h b).natDegree ≤ 16 ∧ (shape7 a h b).coeff 16 = a := by
  have hd : (C (-(1/429))*hermite + C b*bump7 h).natDegree ≤ 15 := by
    apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_C_mul_le _ _).trans hermite_deg)
      ((natDegree_C_mul_le _ _).trans ?_)
    unfold bump7
    dsimp only
    compute_degree!
  constructor
  · apply (natDegree_add_le _ _).trans
    refine max_le ((natDegree_C_mul_le _ _).trans ?_) (by omega)
    rw [Z_eq]
    compute_degree!
  · have h0 : (C (-(1/429))*hermite + C b*bump7 h).coeff 16 = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [shape7,coeff_add,h0,add_zero,coeff_C_mul]
    norm_num [Z,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow,coeff_one]

private def Tracks (f : ℝ × ℝ → Poly) := ∀ i : ℕ, Continuous fun y => (f y).coeff i

private theorem Tracks.fix (p : Poly) : Tracks (fun _ => p) :=
  fun _ => continuous_const

private theorem Tracks.coe (f : ℝ × ℝ → ℝ) (h : Continuous f) : Tracks (fun y => C (f y)) := by
  intro i
  by_cases hz : i = 0
  · simpa [hz] using h
  · simp [coeff_C,hz]; exact continuous_const

private theorem Tracks.add {f g : ℝ × ℝ → Poly} (hf : Tracks f) (hg : Tracks g) :
    Tracks (fun y => f y + g y) := by
  intro i
  simp only [coeff_add]
  exact (hf i).add (hg i)

private theorem Tracks.sub {f g : ℝ × ℝ → Poly} (hf : Tracks f) (hg : Tracks g) :
    Tracks (fun y => f y - g y) := by
  intro i
  simp only [coeff_sub]
  exact (hf i).sub (hg i)

private theorem Tracks.mul {f g : ℝ × ℝ → Poly} (hf : Tracks f) (hg : Tracks g) :
    Tracks (fun y => f y * g y) := by
  intro i
  simp only [coeff_mul]
  exact continuous_finsetSum _ fun _ _ => (hf _).mul (hg _)

private theorem Tracks.pow {f : ℝ × ℝ → Poly} (hf : Tracks f) (n : ℕ) :
    Tracks (fun y => f y ^ n) := by
  induction n with
  | zero => simpa using Tracks.fix 1
  | succ n ih => simpa only [pow_succ] using ih.mul hf

theorem shape7_continuous (a : ℝ) (i : ℕ) :
    Continuous (fun y : ℝ × ℝ => (shape7 a y.1 y.2).coeff i) := by
  have hy := (Tracks.fix (X^2-1)).add (Tracks.coe Prod.fst continuous_fst)
  have hb : Tracks (fun y => bump7 y.1) :=
    (Tracks.fix X).mul ((((hy.pow 7).sub
      ((Tracks.coe (fun y => 7/4*y.1^2) (by fun_prop)).mul (hy.pow 5))).add
      ((Tracks.coe (fun y => 7/8*y.1^4) (by fun_prop)).mul (hy.pow 3))).sub
      ((Tracks.coe (fun y => 7/64*y.1^6) (by fun_prop)).mul hy))
  exact ((Tracks.fix (C a*Z)).add ((Tracks.fix (C (-(1/429))*hermite)).add
    ((Tracks.coe Prod.snd continuous_snd).mul hb))) i

theorem shape7_top_continuous (a : ℝ) :
    Continuous (fun y : ℝ × ℝ => obstructionAt (shape7 a y.1 y.2)) := by
  have hf : Continuous (fun y : ℝ × ℝ => fun i : ℕ => (shape7 a y.1 y.2).coeff i) :=
    continuous_pi (shape7_continuous a)
  have hg : Continuous (fun v : ℕ → ℝ =>
      obstruction (v 16) (v 15) (v 14) (v 13) (v 12) (v 11) (v 10) (v 9) (v 8) (v 7)) := by
    unfold obstruction
    fun_prop
  exact hg.comp hf

theorem shape7_bottom_continuous (a k : ℝ) :
    Continuous (fun y : ℝ × ℝ => bottomEquation (normalizeAt a (shape7 a y.1 y.2)) k) := by
  have hf : Continuous (fun y : ℝ × ℝ => normalizeAt a (shape7 a y.1 y.2)) :=
    continuous_pi fun i => (shape7_continuous a i).div_const a
  exact (bottomEquation_continuous k).comp hf
private theorem root_between {b B : ℝ} (hb : 0 < b) (hu : b < B)
    (F G H : ℝ × ℝ → ℝ) (hF : Continuous F) (hG : Continuous G) (hH : Continuous H)
    (hnear : ∀ᶠ t in 𝓝 b, t ≠ b → 0 < (t-b)*F (0,t))
    (h₁ : G (0,b) < 0) (h₂ : 0 < H (0,b)) :
    ∀ᶠ h : ℝ in 𝓝 0, ∃ t ∈ Ioo (0:ℝ) B, F (h,t) = 0 ∧ G (h,t) < 0 ∧ 0 < H (h,t) := by
  have hs : {y | G y < 0 ∧ 0 < H y} ∈ 𝓝 ((0:ℝ),b) := by
    exact inter_mem (hG.continuousAt.preimage_mem_nhds (Iio_mem_nhds h₁))
      (hH.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h₂))
  obtain ⟨U,hU,W,hW,hUW⟩ := mem_nhds_prod_iff.mp hs
  obtain ⟨l,u,hlu,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (inter_mem hW (Ioo_mem_nhds hb hu)) hnear)
  obtain ⟨l',h₃,h₄⟩ := exists_between hlu.1
  obtain ⟨u',h₅,h₆⟩ := exists_between hlu.2
  have hl' := (hsub (show l' ∈ Ioo l u from ⟨h₃,h₄.trans hlu.2⟩)).2 h₄.ne
  have hu' := (hsub (show u' ∈ Ioo l u from ⟨hlu.1.trans h₅,h₆⟩)).2 h₅.ne'
  have hc (t : ℝ) : Continuous (fun h : ℝ => F (h,t)) :=
    hF.comp (continuous_id.prodMk continuous_const)
  have hl0 : F (0,l') < 0 := by
    by_contra! hn
    exact hl'.not_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) hn)
  have hu0 : 0 < F (0,u') := by
    by_contra! hn
    exact hu'.not_ge (mul_nonpos_of_nonneg_of_nonpos (by linarith) hn)
  filter_upwards [hU,(hc l').continuousAt.tendsto.eventually_lt_const hl0,
    (hc u').continuousAt.tendsto.eventually_const_lt hu0] with h hh hlh huh
  have hg : Continuous (fun t : ℝ => F (h,t)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (h₄.trans h₅).le hg.continuousOn
    (show (0:ℝ) ∈ Icc (F (h,l')) (F (h,u'))
      from ⟨hlh.le,huh.le⟩)
  have hw := (hsub (show t ∈ Ioo l u from
    ⟨h₃.trans_le ht.1,ht.2.trans_lt h₆⟩)).1
  have hh' := hUW (show (h,t) ∈ U ×ˢ W from ⟨hh,hw.1⟩)
  exact ⟨t,hw.2,he,hh'.1,hh'.2⟩

/-- The perturbation can be realized for arbitrarily tight prescribed
upper bounds on the coefficient b. No continuous root selector is required. -/
theorem eventually_program {a b B : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : b < B)
    (hnear : ∀ᶠ t in 𝓝 b, t ≠ b →
      0 < (t-b)*obstructionAt (C a*Z + remainder7 t 0))
    (h₁ : bottomEquation (normalizeAt a (C a*Z + remainder7 b 0)) 1 < 0)
    (h₂ : 0 < bottomEquation (normalizeAt a (C a*Z + remainder7 b 0)) 4) :
    ∀ᶠ h : ℝ in 𝓝 0, ∃ t ∈ Ioo (0:ℝ) B, Feasible 4 (shape7 a h t) := by
  have h := root_between hb hu _ _ _ (shape7_top_continuous a)
    (shape7_bottom_continuous a 1) (shape7_bottom_continuous a 4)
    (by simpa only [shape7_zero] using hnear)
    (by simpa only [shape7_zero] using h₁)
    (by simpa only [shape7_zero] using h₂)
  filter_upwards [h] with h hh
  obtain ⟨t,ht,he,hl,hr⟩ := hh
  have hd := shape7_deg a h t
  exact ⟨t,ht,optimal_program ha hd.1 hd.2 he hl hr⟩

end SignBudget.Four
