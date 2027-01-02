module

public import LogRank.FoldPenalty

/-! A prepared target before sampling and the guarantee for a direction selected after sampling. -/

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

def Restricted (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X)
    (f : Key Z d → ℝ) (a D : ℝ) (K j : ℕ) (F : Matrix (Key Z d) H ℝ) : Prop :=
  ∃ P : Op Z d, Shrink F (regularizer K) P ∧
    ∀ (L : Type) [Fintype L] (A : Matrix (Key Z d) L ℝ), Contractive A →
      (∀ i, A.col i ∈ pos w G (D • z) x) →
      ∀ (s : ℕ), s ≤ j → (s:ℝ) ≤ D →
      en (read A (concat f f + a • f) s) ≤ coefficient K d j * penalty P A

def Tested (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X)
    (f : Key Z d → ℝ) (a D : ℝ) (K j : ℕ) (ρ : ℝ) (R : Matrix (Key Z d) H ℝ) : Prop :=
  ∀ (L : Type) [Fintype L] (A : Matrix (Key Z d) L ℝ), Contractive A →
    (∀ i, A.col i ∈ pos w G (D • z) x) →
    ∀ (s : ℕ), s ≤ j → (s:ℝ) ≤ D →
    ∀ (C : Matrix H L ℝ) (t : ℝ), 0 ≤ t → Cost C t →
    en (read A (concat f f + a • f) s) ≤ coefficient K d j *
      (regularizer K * Angle.mass C + 2 * (Angle.mass (A-R*C) + t*(2*(1-ρ))))

theorem Restricted.tested {F : Matrix (Key Z d) H ℝ} {U R : Matrix (Key V d) I ℝ}
    (ht : Restricted w G z x f θ D K j F)
    (e : Z ↪ V) (hw : ∀ a, u (e a) = w a) (hz : ∀ i a, z' i (e a) = z i a)
    {N : Matrix I H ℝ} (hn : Contractive N) (he : (inject d e)ᵀ * U = F * Nᵀ)
    (hd : Angle.mass (R-U) ≤ 2*(1-ρ)) :
    Tested u G z' x (inject d e *ᵥ f) θ D K j ρ R := by
  obtain ⟨P,hP,h⟩ := ht
  intro L _ A ha hp s hs hD C t ht hc
  have h₀ (i a) : (D • z') i (e a) = (D • z) i a := by
    simp only [Pi.smul_apply,hz]
  have h₁ (i) : ((inject d e)ᵀ * A).col i ∈ pos w G (D • z) x :=
    inject_pos e hw h₀ (hp i)
  rw [read_square]
  exact (h L _ (deep_comp (inject_short d e).trans ha) h₁ s hs hD).trans
    (mul_le_mul_of_nonneg_left
      (penalty_transfer hP (inject_short d e) hn he hd A C ht hc) (coefficient_nn K d j))

end LogRank.Fold
