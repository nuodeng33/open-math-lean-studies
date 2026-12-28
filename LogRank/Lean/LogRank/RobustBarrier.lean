module

public import LogRank.RelativeApproximation

/-! This separation is uniform over all approximants.
The rank used to price them is that of the original matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Saddle

open Finset Real
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {a b u v : ℝ} {w s t : I → ℝ} {F : Matrix X Y ℝ} {r n k h : ℕ}

open Paths
variable {d m : ℕ} {T : Potential X Y}

open LogRank.Positive PolygonXC

variable {P : Bits d → X → ℝ} {Q : Bits d → Y → ℝ}

variable {G : Matrix (Bits (m^2)) (Bits (m^2)) ℝ}

theorem robust_barrier (A p : ℕ) :
    ∃ k₀, 0 < k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      let F := exampleTable (2^k)
      let n := 2^(A*height F.rank^p)
      ∀ G, Near F G → (¬ ∃ T, Relative G n T) ∧ ¬ Width G n := by
  obtain ⟨k₀,hk,he⟩ := fee_small A p 36
  refine ⟨k₀,hk,fun k hv G hg => ?_⟩
  let h := A*height (exampleTable (2^k)).rank^p
  have hm : 1 ≤ 2^k := Nat.two_pow_pos k
  have h₂ : (36:ℝ)*(h+2*(k:ℝ)+4) < (↑(2^k:ℕ):ℝ) := by exact_mod_cast he k hv
  have hb : ¬ ∃ T, Relative G (2^h) T := by
    rintro ⟨T,ht⟩
    have hh := robust_constraint hm hg ht
    linarith only [hh,h₂,log_mass k h,Nat.cast_nonneg (α := ℝ) h,Nat.cast_nonneg (α := ℝ) k]
  exact ⟨hb,fun hw => hb (relative (hg.ceiling hm) hw)⟩

end LogRank.Saddle
