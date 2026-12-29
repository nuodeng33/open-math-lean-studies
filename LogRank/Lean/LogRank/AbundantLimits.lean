module

public import LogRank.AbundantStable
public import LogRank.AbundantInteractive

/-! The same input sets withstand low-cost positive tests, low-depth changes and sparse erasures. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

variable [Fintype X] [Fintype Y] {S U : Finset X} {T V : Finset Y}

structure Limits (f : X → Y → Bool) (h t : ℕ) : Prop where
  scores : ∀ (P : Bool → X → Y → ℝ) (k a : ℕ), (∀ w, Cost (P w) ((2:ℝ)^k)) →
    k+1+a ≤ h → (2:ℝ)^a*Spectrum.scores f t 0 P < (Fintype.card X:ℝ)*Fintype.card Y
  protocols : ∀ (g : X → Y → Bool) (a : ℕ), detCommComplexity g+1+a ≤ h →
    2^a*(Fintype.card X*Fintype.card Y) <
      Fintype.card X*Fintype.card Y + 2^a*(t*changes f g)
  erasures : ∀ (l : ℕ) (E : Matrix X Y ℝ), 8*l+3 ≤ h →
    128*t*nnz E ≤ Fintype.card X*Fintype.card Y → Survives f E l t

omit [Fintype X] [Fintype Y] in
theorem Spread.lower (hh : Spread f S T h t) (hb : b ≤ h) : Spread f S T b t :=
  fun _ hs _ ht hx hy => hh _ hs _ ht
    (hx.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb)))
    (hy.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb)))

omit [Fintype X] [Fintype Y] in
theorem Spread.limits (hh : Spread f S T (q+h) t) (hp : 0 < t)
    (hs : U ⊆ S) (ht : V ⊆ T) (hx : S.card ≤ 2^q*U.card) (hy : T.card ≤ 2^q*V.card)
    (hu : U.Nonempty) (hv : V.Nonempty) : Limits (block f U V) h t := by
  let _ := hu.to_subtype
  let _ := hv.to_subtype
  have he := hh.even hs ht hx hy hu hv
  refine ⟨fun _ _ _ => he.score,fun g _ => he.interactive g,?_⟩
  intro l E hl hE
  have hb : Spread f S T (q+(8*l+3)) t := hh.lower (by omega)
  exact (hb.balance hs ht hx hy).survives hp hE

end LogRank.Abundant
