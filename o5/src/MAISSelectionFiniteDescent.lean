module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic

@[expose] public section

/-!
# O5: terminating exponent extraction at an exponential endpoint

A continuation certificate consists of a nonzero asymptotic coefficient of
the current parameter residual, with rate in the finite original spectrum.
The analytic argument supplying those certificates is separate.
-/

open Filter
open scoped Topology

namespace MAIS.SelectionFiniteDescent

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def rescale (rate : ℝ) (f : ℝ → E) (t : ℝ) : E := Real.exp (-rate * t) • f t

/-- A nonzero limiting residual mode must have strictly smaller rate. -/
theorem rate_lt_of_rescaled_limits {y : ℝ → E} {last rate : ℝ} {w : E}
    (hsmall : Tendsto (rescale last y) atTop (𝓝 0))
    (hlead : Tendsto (rescale rate y) atTop (𝓝 w)) (hw : w ≠ 0) : rate < last := by
  by_contra! hrate
  have hnorm : Tendsto (fun t => ‖rescale last y t‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hsmall
  have hzero : Tendsto (rescale rate y) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hnorm
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hexp : Real.exp (-rate * t) ≤ Real.exp (-last * t) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hrate) ht)
    simp only [rescale, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)
  exact hw (tendsto_nhds_unique hlead hzero)

def evaluate (modes : List (ℝ × E)) (t : ℝ) : E :=
  (modes.map (fun m => Real.exp (m.1 * t) • m.2)).sum

def lastRate (modes : List (ℝ × E)) : ℝ := (modes.getLast?.map Prod.fst).getD 0

/-- A finite expansion with a residual little-o of its last retained exponential. -/
structure PartialExpansion (θ : ℝ → E) where
  modes : List (ℝ × E)
  small : Tendsto (rescale (lastRate modes) (fun t => θ t - evaluate modes t)) atTop (𝓝 0)

namespace PartialExpansion

variable {θ : ℝ → E}

def approximation (p : PartialExpansion θ) : ℝ → E := evaluate p.modes

def residual (p : PartialExpansion θ) (t : ℝ) : E := θ t - p.approximation t

def start (hθ : Tendsto θ atTop (𝓝 0)) : PartialExpansion θ where
  modes := []
  small := by
    change Tendsto (fun t => Real.exp (-(0 : ℝ) * t) • (θ t - 0)) atTop (𝓝 0)
    simpa using hθ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem lastRate_append (modes : List (ℝ × E)) (rate : ℝ) (w : E) :
    lastRate (modes ++ [(rate, w)]) = rate := by
  rw [lastRate, List.getLast?_append_cons]
  rfl

/-- Subtracting the certified leading mode produces the next small residual. -/
def append (p : PartialExpansion θ) (rate : ℝ) (w : E)
    (h : Tendsto (rescale rate p.residual) atTop (𝓝 w)) : PartialExpansion θ where
  modes := p.modes ++ [(rate, w)]
  small := by
    rw [lastRate_append]
    have hsub := h.sub (tendsto_const_nhds (x := w))
    rw [sub_self] at hsub
    apply hsub.congr
    intro t
    have hexp : Real.exp (-rate * t) * Real.exp (rate * t) = 1 := by
      rw [← Real.exp_add, show -rate * t + rate * t = 0 by ring, Real.exp_zero]
    simp only [residual, approximation, evaluate, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero, rescale, ← sub_sub, smul_sub,
      smul_smul, hexp, one_smul]

end PartialExpansion

open PartialExpansion

variable {θ : ℝ → E}

/-- One valid step uses a nonzero mode from the original spectrum. The strict
rate inequality and next residual estimate are consequences of the certificate. -/
def Extracts (spectrum : Finset ℝ) (p q : PartialExpansion θ) : Prop :=
  ∃ rate ∈ spectrum, ∃ w : E, w ≠ 0 ∧
    ∃ h : Tendsto (rescale rate p.residual) atTop (𝓝 w), q = p.append rate w h

def remaining (spectrum : Finset ℝ) (p : PartialExpansion θ) : ℕ :=
  (spectrum.filter (fun r => r < lastRate p.modes)).card

theorem remaining_decreases {spectrum : Finset ℝ} {p q : PartialExpansion θ}
    (h : Extracts spectrum p q) : remaining spectrum q < remaining spectrum p := by
  obtain ⟨rate, hmem, w, hw, hlimit, rfl⟩ := h
  have hlt := rate_lt_of_rescaled_limits p.small hlimit hw
  unfold remaining
  change (spectrum.filter (fun r => r < lastRate (p.modes ++ [(rate, w)]))).card < _
  rw [PartialExpansion.lastRate_append]
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨hrS, hr⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨hrS, hr.trans hlt⟩
  · intro heq
    have hin : rate ∈ spectrum.filter (fun r => r < lastRate p.modes) := Finset.mem_filter.mpr ⟨hmem, hlt⟩
    rw [← heq] at hin
    exact (lt_irrefl rate) (Finset.mem_filter.mp hin).2

/-- Any extraction procedure with certified continuations reaches a terminal
expansion by finitely many valid steps, starting at any expansion. -/
theorem reaches_terminal (spectrum : Finset ℝ) (terminal : PartialExpansion θ → Prop)
    (advance : ∀ p, terminal p ∨ ∃ q, Extracts spectrum p q) (p : PartialExpansion θ) :
    ∃ q, Relation.ReflTransGen (Extracts spectrum) p q ∧ terminal q := by
  refine (measure (remaining (θ := θ) spectrum)).wf.induction
    (C := fun p => ∃ q, Relation.ReflTransGen (Extracts spectrum) p q ∧ terminal q) p ?_
  intro p ih
  rcases advance p with hp | ⟨q, hstep⟩
  · exact ⟨p, Relation.ReflTransGen.refl, hp⟩
  · obtain ⟨last, hpath, hlast⟩ := ih q (remaining_decreases hstep)
    exact ⟨last, Relation.ReflTransGen.head hstep hpath, hlast⟩

/-- A nonzero finite limit of the rescaled auxiliary scalar forces equality of
the two rates and gives scalar limit one. -/
theorem scalar_rate_eq {μ rate b : ℝ}
    (h : Tendsto (rescale rate (fun t => Real.exp (μ * t))) atTop (𝓝 b)) (hb : b ≠ 0) :
    rate = μ ∧ b = 1 := by
  have hexp : Tendsto (fun t : ℝ => Real.exp ((μ - rate) * t)) atTop (𝓝 b) := by
    apply h.congr
    intro t
    rw [rescale, smul_eq_mul, ← Real.exp_add]
    congr 1
    ring
  rcases lt_trichotomy μ rate with hlt | heq | hgt
  · have hzero := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hlt))
    exact (hb (tendsto_nhds_unique hexp hzero)).elim
  · subst rate
    simp only [sub_self, zero_mul, Real.exp_zero] at hexp
    exact ⟨rfl, tendsto_nhds_unique hexp tendsto_const_nhds⟩
  · have hinf := Real.tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos (sub_pos.mpr hgt)).mpr tendsto_id)
    exact (not_tendsto_nhds_of_tendsto_atTop hinf b hexp).elim

/-- A uniform Lipschitz estimate on the pair of paths transfers the asymptotic
coefficient from the approximant to the actual output. -/
theorem tendsto_rescaled_output {θ P : ℝ → E} (V : E → F) {μ K : ℝ} {v₀ : F}
    (hP : Tendsto (rescale μ (V ∘ P)) atTop (𝓝 v₀))
    (hy : Tendsto (rescale μ (fun t => θ t - P t)) atTop (𝓝 0))
    (hLip : ∀ᶠ t in atTop, ‖V (θ t) - V (P t)‖ ≤ K * ‖θ t - P t‖) :
    Tendsto (rescale μ (V ∘ θ)) atTop (𝓝 v₀) := by
  have hnorm := (tendsto_zero_iff_norm_tendsto_zero.mp hy).const_mul K
  rw [mul_zero] at hnorm
  have hdiff : Tendsto (rescale μ (fun t => V (θ t) - V (P t))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hnorm
    filter_upwards [hLip] with t ht
    simpa only [rescale, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      mul_left_comm K] using mul_le_mul_of_nonneg_left ht (Real.exp_nonneg (-μ * t))
  apply (show Tendsto (fun t => rescale μ (V ∘ P) t +
        rescale μ (fun s => V (θ s) - V (P s)) t) atTop (𝓝 v₀) from by
    simpa only [add_zero] using hP.add hdiff).congr
  intro t
  simp [rescale, smul_sub, add_sub_cancel]

def unitDirection (v : F) : F := ‖v‖⁻¹ • v

theorem continuousAt_unitDirection {v : F} (hv : v ≠ 0) : ContinuousAt unitDirection v := by
  unfold unitDirection
  exact (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hv)).smul continuous_id.continuousAt

theorem unitDirection_pos_smul (v : F) {a : ℝ} (ha : 0 < a) :
    unitDirection (a • v) = unitDirection v := by
  simp [unitDirection, norm_smul, Real.norm_eq_abs, abs_of_pos ha, smul_smul, ha.ne']

/-- The auxiliary-coordinate terminal case supplies an actual nonzero limiting
output direction, independent of the common decaying scalar. -/
theorem auxiliary_scalar_terminal {θ P : ℝ → E} (V : E → F) {μ rate b K : ℝ} {v₀ : F}
    (hAug : Tendsto (rescale rate (fun t => (θ t - P t, Real.exp (μ * t)))) atTop (𝓝 (0, b)))
    (hb : b ≠ 0) (hv₀ : v₀ ≠ 0)
    (hP : Tendsto (rescale μ (V ∘ P)) atTop (𝓝 v₀))
    (hLip : ∀ᶠ t in atTop, ‖V (θ t) - V (P t)‖ ≤ K * ‖θ t - P t‖) :
    rate = μ ∧ b = 1 ∧ Tendsto (rescale μ (V ∘ θ)) atTop (𝓝 v₀) ∧
      Tendsto (fun t => unitDirection (V (θ t))) atTop (𝓝 (unitDirection v₀)) := by
  have hscalar : Tendsto (rescale rate (fun t => Real.exp (μ * t))) atTop (𝓝 b) :=
    (continuous_snd.tendsto (0, b)).comp hAug
  obtain ⟨rfl, h_one⟩ := scalar_rate_eq hscalar hb
  have hy : Tendsto (rescale rate (fun t => θ t - P t)) atTop (𝓝 0) :=
    (continuous_fst.tendsto (0, b)).comp hAug
  have hout := tendsto_rescaled_output V hP hy hLip
  refine ⟨rfl, h_one, hout, ?_⟩
  apply ((continuousAt_unitDirection hv₀).tendsto.comp hout).congr
  intro t
  exact unitDirection_pos_smul (V (θ t)) (Real.exp_pos _)

/-- The exact-zero and auxiliary-scalar cases at a stopping expansion. -/
inductive TerminalCertificate (V : E → F) (p : PartialExpansion θ) : Prop where
  | zero (h : ∀ᶠ t in atTop, V (θ t) = 0)
  | scalar (μ rate b K : ℝ) (v₀ : F) (hb : b ≠ 0) (hv₀ : v₀ ≠ 0)
      (hAug : Tendsto (rescale rate (fun t => (p.residual t, Real.exp (μ * t)))) atTop (𝓝 (0, b)))
      (hP : Tendsto (rescale μ (V ∘ p.approximation)) atTop (𝓝 v₀))
      (hLip : ∀ᶠ t in atTop, ‖V (θ t) - V (p.approximation t)‖ ≤ K * ‖p.residual t‖)

/-- For a vanishing path, an analytic certificate at each partial expansion
suffices for eventual exact zero or a nonzero limiting output direction. -/
theorem endpoint_of_certified_extraction (spectrum : Finset ℝ) (V : E → F)
    (hθ : Tendsto θ atTop (𝓝 0))
    (advance : ∀ p : PartialExpansion θ, TerminalCertificate V p ∨ ∃ q, Extracts spectrum p q) :
    (∀ᶠ t in atTop, V (θ t) = 0) ∨
      ∃ μ : ℝ, ∃ v₀ : F, v₀ ≠ 0 ∧ Tendsto (rescale μ (V ∘ θ)) atTop (𝓝 v₀) ∧
        Tendsto (fun t => unitDirection (V (θ t))) atTop (𝓝 (unitDirection v₀)) := by
  obtain ⟨p, _, hterm⟩ := reaches_terminal spectrum (TerminalCertificate V) advance (start hθ)
  cases hterm with
  | zero h => exact Or.inl h
  | scalar μ rate b K v₀ hb hv₀ hAug hP hLip =>
    obtain ⟨_, _, hout, hunit⟩ := auxiliary_scalar_terminal V hAug hb hv₀ hP hLip
    exact Or.inr ⟨μ, v₀, hv₀, hout, hunit⟩

#print axioms rate_lt_of_rescaled_limits
#print axioms PartialExpansion.append
#print axioms reaches_terminal
#print axioms scalar_rate_eq
#print axioms tendsto_rescaled_output
#print axioms auxiliary_scalar_terminal
#print axioms endpoint_of_certified_extraction

end

end MAIS.SelectionFiniteDescent
