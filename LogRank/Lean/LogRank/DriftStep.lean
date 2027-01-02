module

public import LogRank.DriftPrice

/-! Propagate separate estimates through a measured slot, keeping one right factor for all slots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Drift

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}

variable {P : X → Y → Matrix (Key Z d) I ℝ} {R : X → Op Z d}
    {T V₀ : X → Finset Y} {F : X → Y → Matrix (Key Z d) H ℝ}

def Closed (φ : Morph w G z u z' d) (U : Matrix (Key V d) (Key Z d) ℝ)
    (P : X → Y → Matrix (Key Z d) I ℝ)
    (F : X → Y → Matrix (Key Z d) H ℝ) (T : X → Finset Y)
    (D τ ξ : ℝ) (j : ℕ) : Prop :=
  ∀ x, ∀ y ∈ T x, ∀ (L : Type) [Fintype L],
    ∀ (A : Matrix (Key V d) L ℝ), Contractive A →
      (∀ i, (damp V d D * A).col i ∈ pos u G z' x) →
      ∀ (C : Matrix H L ℝ) (s : ℕ), s ≤ j → (s:ℝ) ≤ D →
        Square.measure (φ.opᵀ * (damp V d D * A)) (P x y) s ≤
          4*(2^j-1) * price τ ξ C (A - U*(F x y)*C)

def Shows (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (γ β S : ℝ)
    (R : X → Op Z d) (P : X → Y → Matrix (Key Z d) I ℝ)
    (F : X → Y → Matrix (Key Z d) H ℝ) (T : X → Finset Y) (τ ξ : ℝ) : Prop :=
  ∀ x, ∀ y ∈ T x,
     let M := F₀ (d := d) w G (γ • β • z) x * spun (Grade.transfer w G z γ β R S x *
                divide γ β (P x y))
     opLE M τ ∧ opLE ((F x y)ᵀ * M) ξ

theorem start (he : ∀ x y, E₀ (d := d) w G z x * P x y = 0) :
    Closed (Morph.ident w G z d) 1 P F T D τ ξ 0 := by
  intro x y _ _ _ A _ _ C s hs _
  rw [Nat.eq_zero_of_le_zero hs,Square.measure_zero z x _ _ (ordinary_zero x y (he x y))]
  simp

theorem step {φ : Morph (Grade.next w G) G (enlarge w G z γ β R S) u z' d}
    {U : Matrix (Key V d) (Key (W Z d) d) ℝ} (h : Frame φ U β j)
    (hγ : 1 ≤ γ) (hβ : 1 ≤ β) (hD : γ ≤ D)
    (he : ∀ x y, E₀ (d := d) w G z x * P x y = 0)
    (hg : Shows w G z γ β S R P (fun x y => aim D γ β j (F x y)) T τ ξ)
    (hn : Closed φ U (remain w G z γ β R S P) (fun x y => J Z d * F x y) T D τ ξ j) :
    Closed ((move w G z γ R S hβ).chain φ) (U * J Z d) P F T D τ ξ (j+1) := by
  intro x y hy L _ A hc hp C s hs hs'
  cases s with
  | zero =>
    rw [Square.measure_zero z x _ _ (ordinary_zero x y (he x y))]
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (one_le_pow₀ (by norm_num))))
      (price_nn _ _)
  | succ s =>
    have hsa : (s:ℝ) ≤ D := (Nat.cast_le.mpr (Nat.le_succ s)).trans hs'
    have hh := hn x y hy L A hc hp C s (by omega) hsa
    have hp' (i) : (φ.opᵀ * (damp V d D * A)).col i ∈
        pos (Grade.next w G) G (enlarge w G z γ β R S) x :=
      φ.pulls x (hp i)
    have hh' : φ.opᵀ * (damp V d D * A) = damp (W Z d) d D * (φ.opᵀ * A) := by
      rw [← Matrix.mul_assoc,φ.commutes,Matrix.mul_assoc]
    rw [hh'] at hp' hh
    have hco : Contractive φ.op := φ.energy
    have hcm : Contractive (φ.opᵀ * A) := by
      intro v
      rw [Moment.test,← mulVec_mulVec]
      exact (hco.trans _).trans (hc _)
    change Square.measure ((φ.op * (J Z d * damp Z d β))ᵀ * (damp V d D * A))
      (P x y) (s+1) ≤ _
    rw [transpose_mul,Matrix.mul_assoc,hh',transpose_mul,damp_symm,Matrix.mul_assoc]
    have hx := pull_price hγ hD h (hg x y hy).1 (hg x y hy).2 A C
    apply (response w G z γ β R S x _ (φ.opᵀ * A)
      hγ hD s hsa hcm hp').trans
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hh hx) (by norm_num : (0:ℝ) ≤ 2))
    rw [Matrix.mul_assoc U (J Z d),pow_succ]
    exact le_of_eq (by ring)

end LogRank.Drift
