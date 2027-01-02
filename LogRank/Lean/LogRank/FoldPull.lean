module

public import LogRank.FoldWord
public import LogRank.DriftRoute

/-! Coordinate restrictions preserve true low moments, projection pairings and the physical dilation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fold

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}
    {x : X} {K m n h l W a N t : ℕ}


theorem inject_en (e : Z ↪ V) (f : Key Z d → ℝ) : en (inject d e *ᵥ f) = en f := by
  rw [en,adjoint,inject_left]
  rfl

theorem inject_short (d : ℕ) (e : Z ↪ V) : Contractive (inject d e) :=
  fun v => (inject_en e v).le

theorem inject_damp (d : ℕ) (e : Z ↪ V) (D : ℝ) :
    inject d e * damp Z d D = damp V d D * inject d e := by
  ext a b
  rw [mul_damped,damp_mul]
  by_cases he : a = along d e b
  · rw [he,along_length,mul_comm]
  simp [inject,he]

omit [Fintype Z] in
theorem inject_eval (d : ℕ) (e : Z ↪ V) (v : V → ℝ) :
    (inject d e)ᵀ *ᵥ Jet.eval v = Jet.eval (v ∘ e) := by
  funext a
  rw [inject_pull]
  exact congrArg List.prod List.map_map

omit [Fintype Z] in
theorem inject_space (e : Z ↪ V) (hz : ∀ i a, z' i (e a) = z i a)
    {v : Key V d → ℝ} (hv : v ∈ space z' x) :
    (inject d e)ᵀ *ᵥ v ∈ space z x := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    rw [inject_eval,show (z' i-z' x) ∘ e = z i-z x by
      funext a; simp only [Function.comp_apply,Pi.sub_apply,hz]]
    exact eval_mem _ _ _
  | zero => rw [mulVec_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [mulVec_add]
    exact Submodule.add_mem _ ha hb
  | smul c v _ h =>
    rw [mulVec_smul]
    exact Submodule.smul_mem _ c h

omit [Fintype Z] in
theorem inject_broad (e : Z ↪ V) (hw : ∀ a, u (e a) = w a)
    (hz : ∀ i a, z' i (e a) = z i a)
    {v : Key V d → ℝ} (hv : v ∈ broad u W z' x) :
    (inject d e)ᵀ *ᵥ v ∈ broad w W z x := by
  obtain ⟨q,hq,he⟩ := hv
  refine ⟨_,inject_space e hz hq,?_⟩
  intro a ha
  rw [inject_pull,inject_pull]
  exact he _ ((along_wt e hw a).trans_le ha)

omit [Fintype Z] in
theorem inject_pos (e : Z ↪ V) (hw : ∀ a, u (e a) = w a)
    (hz : ∀ i a, z' i (e a) = z i a)
    {v : Key V d → ℝ} (hv : v ∈ pos u W z' x) :
    (inject d e)ᵀ *ᵥ v ∈ pos w W z x :=
  ⟨inject_broad e hw hz hv.1,by rw [inject_pull,along_empty,hv.2]⟩

theorem project_pair (e : Z ↪ V) (hw : ∀ a, u (e a) = w a)
    (hz : ∀ i a, z' i (e a) = z i a)
    (x : X) (W : ℕ) (f : Key Z d → ℝ) :
    let q := E₀ u W z' x *ᵥ inject d e *ᵥ f
    q ⬝ᵥ (inject d e *ᵥ E₀ w W z x *ᵥ f) = en q := by
  intro q
  have hq : q ∈ broad u W z' x := E₀_mem _ _ _ _ _
  change _ = q ⬝ᵥ (E₀ u W z' x *ᵥ inject d e *ᵥ f)
  rw [E₀_dot u W z' x hq,adjoint,adjoint (inject d e),E₀_dot w W z x (inject_broad e hw hz hq)]

end LogRank.Fold
