module

public import LogRank.GradeChargeEval

/-! A low-weight measurement controls the residual even for a probe chosen after every extension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

variable (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (A : X → Matrix (Key Z d) (Key Z d) ℝ)
    {S : ℝ} (x : X)

variable [Fintype Z] {γ : ℝ}

omit [Fintype Z] in
theorem low_add (u v : Key Z d → ℝ) : low w G (u+v) = low w G u + low w G v := by
  funext a
  by_cases h : wt w a ≤ G <;> simp [low,h]

omit [Fintype Z] in
theorem low_smul (c : ℝ) (v : Key Z d → ℝ) : low w G (c • v) = c • low w G v := by
  funext a
  by_cases h : wt w a ≤ G <;> simp [low,h]

theorem charge_space (hw : RangeOK w G) (hS : 0 < S) (hγ : γ ≠ 0)
    (hA : ∀ i p, (A i).col p ∈ pos w G (γ • z) i)
    (p : Key Z d) {v : Key (W Z d) d → ℝ} (hv : v ∈ space (addLetters w G z A S) x) :
    mix (damp Z d γ *ᵥ (A x).col p) ((J Z d)ᵀ *ᵥ v) -
      charge γ S (low (next w G) G v) p ∈ broad w G z x := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    exact charge_generator w G z A x hw hS hγ hA i p
  | zero =>
    have he : low (next w G) G (0 : Key (W Z d) d → ℝ) = 0 := by funext a; simp [low]
    rw [he,mulVec_zero,mix_zero',charge,Jet.read_zero,smul_zero,mulVec_zero,mulVec_zero,sub_zero]
    exact Submodule.zero_mem _
  | add u v _ _ hu hv =>
    rw [low_add,mulVec_add,mix_add',charge,read_add,smul_add,mulVec_add,mulVec_add,
        add_sub_add_comm]
    exact Submodule.add_mem _ hu hv
  | smul a v _ hv =>
    rw [low_smul,mulVec_smul,mix_smul',charge,read_smul,smul_comm,mulVec_smul,
        mulVec_smul,← smul_sub]
    exact Submodule.smul_mem _ a hv

theorem charge_broad (hw : RangeOK w G) (hS : 0 < S) (hγ : γ ≠ 0)
    (hA : ∀ i p, (A i).col p ∈ pos w G (γ • z) i)
    (p : Key Z d) {v : Key (W Z d) d → ℝ} (hv : v ∈ broad (next w G) G (addLetters w G z A S) x) :
    mix (damp Z d γ *ᵥ (A x).col p) ((J Z d)ᵀ *ᵥ v) -
      charge γ S (low (next w G) G v) p ∈ broad w G z x := by
  obtain ⟨v',hv',he⟩ := hv
  have hl : low (next w G) G v = low (next w G) G v' := by
    funext a
    unfold low
    split
    · exact he a ‹_›
    rfl
  rw [hl]
  obtain ⟨u,hu,h⟩ := charge_space w G z A x hw hS hγ hA p hv'
  refine ⟨u,hu,fun a ha => ?_⟩
  rw [← h a ha,Pi.sub_apply,Pi.sub_apply]
  apply congrArg (· - _)
  apply short_agree w G ha
  intro i j hij _
  change _ * ((J Z d)ᵀ *ᵥ v) j = _ * ((J Z d)ᵀ *ᵥ v') j
  rw [J_read,J_read,he (old j) (by rw [wt_old]; omega)]

end LogRank.Grade
