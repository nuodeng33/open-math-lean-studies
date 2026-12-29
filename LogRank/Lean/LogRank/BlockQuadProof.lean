module

public import LogRank.BlockQuadRule

/-! Inductively build a common finite list for every subsequent choice of the quadratic identities. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockQuad

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt
variable {s t l α β ρ γ : ℝ}

variable [Fintype I]

variable {u : I → ℝ} {R : Matrix I I ℝ} {D : I → Matrix I I ℝ}

variable [Fintype J] {a : X → I → ℝ}
  {z L : X → J → ℝ} {V : X → (I → ℝ) → J → ℝ}

theorem start (H : Gain a s ρ z L V) : Data a s ρ (Fintype.card J) 0 z L := by
  refine ⟨by simp,H.unit,H.self,fun x => ?_,fun x R D _ v => ?_⟩
  · simpa using H.fixed x
  exact ⟨V x v,H.bound x v,fun i => H.read x i v⟩

variable [Fintype U] {p q : X → U → ℝ}

theorem Data.more (H : Data a s ρ (Fintype.card J) n p q)
    (G : Gain a s ρ z L V) (hs : 0 < s) (hρ : 0 ≤ ρ) :
    Data a s ρ (Fintype.card J) (n+1)
      (fun x => tensor (p x) (z x)) (fun x => tensor (q x) (L x)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Fintype.card_prod,H.size,pow_succ _ (n+1)]
  · intro x
    rw [mul_dot,H.unit,G.unit,one_mul]
  · intro x
    rw [mul_dot,H.self,G.self,one_mul]
  · intro x
    rw [mul_dot,H.norm,G.fixed,pow_succ _ (n+1)]
  intro x R D he v
  choose W hW hr using fun j => H.read x R D he (D j *ᵥ v)
  refine ⟨tensor (q x) (V x (R *ᵥ v)) + place (V x) W,?_,?_⟩
  · apply (pair_cap _ _).trans
    rw [mul_dot,H.norm,charge]
    have h₀ := mul_le_mul_of_nonneg_left (G.bound x (R *ᵥ v))
      (show 0 ≤ (1+1/s)^(n+1) by positivity)
    have h₁ := (G.place_sq x W).trans
      (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) fun j _ => hW j) hρ)
    linarith only [h₀,h₁]
  intro i
  rw [add_dotProduct,mul_dot,G.read,G.place_dot,mul_dot,he i v]
  have hx : (fun j => W j ⬝ᵥ p i) =
      (q x ⬝ᵥ p i) • (fun j => (D j *ᵥ v) ⬝ᵥ (a i-a x)) := funext fun j => hr j i
  rw [hx,dotProduct_smul,smul_eq_mul]
  ring

end LogRank.BlockQuad
