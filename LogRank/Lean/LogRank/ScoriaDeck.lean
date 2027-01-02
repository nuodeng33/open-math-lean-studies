module

public import LogRank.ScoriaFailure

/-! The obstruction retains the actual coefficient pair from the physical test. -/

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

variable {δ ε α : ℝ}
open WeightToll (bill)
open Square.Fast


open Square.Fast.Brook (bandTime)

def Challenged (K d k : ℕ) (ρ ε δ α L : ℝ) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (f u : Coef I (k+k)) (P : Op I (k+k)),
    en f ≤ 1 ∧ Jade.Target P ε u ∧ f (empty I (k+k)) = 0 ∧
    DegreeLE f k ∧ en (dilate (((k+k:ℕ):ℝ)*α) f) ≤ 1 ∧
    L ≤ f ⬝ᵥ u + δ ∧ Scoria.Obstructed K d ρ ε δ α L f u P

theorem WithClocks.challenge {L : ℝ} (hs : WithClocks K d k ρ ε δ α L) :
    Challenged K d k ρ ε δ α L := by
  unfold WithClocks at hs
  rw [two_mul] at hs
  obtain ⟨I,inst,f,u,P,hg,ht,hz,hk,hf,he,_,hx,_⟩ := hs
  exact ⟨I,inst,f,u,P,hg,ht,hz,hk,hf,he,Scoria.obstruction hk hz hf ht.symm he hx⟩

end LogRank.Fold
