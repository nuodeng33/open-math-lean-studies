module

public import LogRank.FoldAngle
public import LogRank.FoldRead

/-! Directions may depend on the measured minimum. The rule producing them must commute with adjoining unused letters. -/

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


structure Guide (n d h : ℕ) where
  act : ∀ {I : Type} [Fintype I], (I → ℕ) → (Key I n → ℝ) →
    Matrix (Key I d) (Key I h) ℝ
  small : ∀ {I : Type} [Fintype I] (s : I → ℕ) (v : Key I n → ℝ),
    Angle.mass (act s v) ≤ en v
  close : ∀ {I : Type} [Fintype I] (s : I → ℕ) (v p : Key I n → ℝ),
    Angle.mass (act s v - act s p) ≤ en (v-p)
  lift : ∀ {I J : Type} [Fintype I] [Fintype J] {s : I → ℕ} {r : J → ℕ}
    (e : I ↪ J), (∀ a, r (e a) = s a) → ∀ v : Key I n → ℝ,
    act r (inject n e *ᵥ v) = inject d e * act s v * (inject h e)ᵀ

def lens (a : ℕ → ℝ) (u : V → ℕ) (z' : X → V → ℝ) :=
  fun x i => a (u i) * z' x i

def fit (W : ℕ) (a : ℕ → ℝ) (u : V → ℕ) (z' : X → V → ℝ) (x : X)
    (e : Z ↪ V) (p : Key Z n → ℝ) :=
  E₀ u W (lens a u z') x *ᵥ inject n e *ᵥ p

theorem fit_le (W : ℕ) (a : ℕ → ℝ) (u : V → ℕ) (z' : X → V → ℝ) (x : X)
    (e : Z ↪ V) (p : Key Z n → ℝ) :
    size (fit W a u z' x e p) ≤ size p :=
  size_le (size_nn _) (by
    rw [size_sq]
    exact (E₀_short u W (lens a u z') x (inject n e *ᵥ p)).trans_eq (inject_en e p))

theorem fit_pair {v : I → ℕ} {q : X → I → ℝ} (e : Z ↪ V) (i : V ↪ I)
    (hv : ∀ a, v (i a) = u a) (hq : ∀ x a, q x (i a) = z' x a)
    (W : ℕ) (a : ℕ → ℝ) (x : X) (p : Key Z n → ℝ) :
    let r := fit W a v q x (e.trans i) p
    r ⬝ᵥ (inject n i *ᵥ fit W a u z' x e p) = en r := by
  have hz (t : X) (l : V) : lens a v q t (i l) = lens a u z' t l := by
    rw [lens,lens,hv,hq]
  unfold fit
  rw [inject_trans,← mulVec_mulVec]
  exact project_pair i hv hz x W _

end LogRank.Fold
