module

public import LogRank.FoldSeries

/-! The same measured polynomial and the exact sign labels survive a change of alphabet. -/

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


open Drift (regularizer penalty coefficient reserve)
variable {ρ θ : ℝ} {a₀ : ℕ → ℝ} {v : I → ℕ} {q : X → I → ℝ}
    {g : X → Y → Bool} {T T' : X → Finset Y} {y : Y}
    {e : Z ↪ V} {P : Guide n d h} {p : Key Z n → ℝ} {f : Key Z d → ℝ}

variable {g₀ q₀ e₀ p₀ : ℕ} {F : X → Y → Key Z d → ℝ}
    {P₀ : X → Y → Guide n d h} {p' : X → Y → Key Z n → ℝ}

def raw (e : Z ↪ V) (β : ℝ) (j : ℕ) (f : Key Z d → ℝ) :=
  inject d e *ᵥ damp Z d (β^j) *ᵥ f

theorem signal_raw (e : Z ↪ V) (β D : ℝ) (j : ℕ) (f : Key Z d → ℝ) :
    inject d e *ᵥ signal j β D f = damp V d D *ᵥ raw e β j f := by
  simp only [signal,raw,mulVec_mulVec,← Matrix.mul_assoc,← inject_damp]

omit [Fintype V] in
theorem raw_low (he : ∀ a, u (e a) = w a) (hf : Low w G f) :
    Low u G (raw e β j f) := by
  intro a ha
  by_cases h : a ∈ Set.range (along d e)
  · obtain ⟨b,rfl⟩ := h
    rw [along_wt e he] at ha
    rw [raw,inject_mulVec,damp_apply,hf b ha,mul_zero]
  exact inject_zero _ _ _ h

omit [Fintype V] in
theorem raw_degree (e : Z ↪ V) (hf : DegreeLE f k) : DegreeLE (raw e β j f) k := by
  intro a ha
  by_cases h : a ∈ Set.range (along d e)
  · obtain ⟨b,rfl⟩ := h
    rw [along_length] at ha
    rw [raw,inject_mulVec,damp_apply,hf b ha,mul_zero]
  exact inject_zero _ _ _ h

theorem raw_eval (hβ : 1 ≤ β) (he : ∀ x a, z' x (e a) = β^j * z x a)
    (x i : X) (f : Key Z d → ℝ) :
    Jet.eval (z' i-z' x) ⬝ᵥ raw e β j f = Jet.eval (z i-z x) ⬝ᵥ f := by
  have h : (z' i-z' x) ∘ e = (β^j • z) i - (β^j • z) x := by
    funext a
    simp only [Function.comp_apply,Pi.sub_apply,he,Pi.smul_apply,smul_eq_mul]
  rw [raw,adjoint,inject_eval,h]
  exact (Recoding.enlarge z d (one_le_pow₀ hβ)).eval x i f

theorem raw_norm (hβ : 1 ≤ β) (he : ∀ x a, z' x (e a) = β^j * z x a)
    (hf : Normalized g z T b m k x y f) :
    Normalized g z' T b m k x y (raw e β j f) := by
  refine ⟨raw_degree e hf.degree,?_,?_,?_,?_⟩
  · rw [raw,← along_empty d e,inject_mulVec,damp_empty,hf.at_zero]
  · rw [raw,inject_en]
    exact (damp_contractive Z d (one_le_pow₀ hβ) f).trans hf.energy
  · intro i
    rw [raw_eval hβ he]
    exact hf.values _
  intro hy i
  rw [raw_eval hβ he]
  exact hf.exact_on hy i

end LogRank.Fold
