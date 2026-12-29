module

public import LogRank.SwapBasisToll

/-! One initial signal block followed by repeated label blocks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapBasis

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt BlockQuad BlockComm ColumnCost
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype J] {a : X → I → ℝ} {g : X → J → ℝ}
  {x : X} {D : J → Matrix I I ℝ}

structure Record [Fintype U] (a : X → I → ℝ) (g : X → J → ℝ)
    (s ρ : ℝ) (m n : ℕ) (p q : X → U → ℝ) : Prop where
  size : Fintype.card U ≤ m^(n+1)
  unit : ∀ x, p x ⬝ᵥ p x = 1
  self : ∀ x, q x ⬝ᵥ p x = 1
  norm : ∀ x, q x ⬝ᵥ q x = (1+1/s)^(n+1)
  read : ∀ x D, Reads a g x D →
    ∀ v, ∃ l : U → ℝ,
      l ⬝ᵥ l ≤ toll s ρ a x D n v ∧
      ∀ i, l ⬝ᵥ p i = (q x ⬝ᵥ p i) * (v ⬝ᵥ (a i - a x))

variable [Fintype U] {p q : X → U → ℝ}

theorem beginAt {W : X → (I → ℝ) → U → ℝ} (H : Gain a s ρ p q W)
    (hc : Fintype.card U ≤ m) : Record a g s ρ m 0 p q := by
  refine ⟨by simpa using hc,H.unit,H.self,fun x => ?_,fun x D _ v => ?_⟩
  · simpa using H.fixed x
  exact ⟨W x v,H.bound x v,fun i => H.read x i v⟩

variable [Fintype Z] {z L : X → Z → ℝ} {V : X → (J → ℝ) → Z → ℝ}

theorem Record.more (H : Record a g s ρ m n p q)
    (G : Gain g s ρ z L V) (hs : 0 < s) (hρ : 0 ≤ ρ)
    (hc : Fintype.card Z ≤ m) :
    Record a g s ρ m (n+1)
      (fun x => tensor (p x) (z x)) (fun x => tensor (q x) (L x)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Fintype.card_prod,pow_succ _ (n+1)]
    exact Nat.mul_le_mul H.size hc
  · intro x
    rw [mul_dot,H.unit,G.unit,one_mul]
  · intro x
    rw [mul_dot,H.self,G.self,one_mul]
  · intro x
    rw [mul_dot,H.norm,G.fixed,pow_succ _ (n+1)]
  intro x D he v
  choose W hW hr using fun j => H.read x D he (D j *ᵥ v)
  refine ⟨tensor (q x) (V x (closeAt a x D v)) + place (V x) W,?_,?_⟩
  · apply (pair_cap _ _).trans
    rw [mul_dot,H.norm,toll]
    have h₀ := mul_le_mul_of_nonneg_left (G.bound x (closeAt a x D v))
      (show 0 ≤ (1+1/s)^(n+1) by positivity)
    have h₁ := (G.place_sq x W).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun j _ => hW j) hρ)
    linarith only [h₀,h₁]
  intro i
  rw [add_dotProduct,mul_dot,G.read,G.place_dot,mul_dot,he.center i]
  have hx : (fun j => W j ⬝ᵥ p i) =
      (q x ⬝ᵥ p i) • (fun j => (D j *ᵥ v) ⬝ᵥ (a i-a x)) := funext fun j => hr j i
  rw [hx,dotProduct_smul,smul_eq_mul]
  ring

end LogRank.SwapBasis
