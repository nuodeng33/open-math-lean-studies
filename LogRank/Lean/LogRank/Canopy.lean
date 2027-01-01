module

public import LogRank.CanopyTarget

/-! Consequences of exceeding the threshold, with tensor length and errors in terms of the input rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


open LogRankConjecture
variable {f : X → Y → Bool} {x : X → H → ℝ} {y : Y → H → ℝ}
variable {k n d e g p q m : ℕ}

variable {r a b : ℕ}

set_option exponentiation.threshold 500000

variable [Fintype X] [Fintype Y]

theorem hard_table (hd : 1000000 ≤ d) (hf : (commMatrix f).rank ≤ r)
    (hc : target d r < (detCommComplexity f:ℝ)) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (l : I ↪ X) (p : J ↪ Y) (U : Finset I) (T : Finset J)
      (m q K : ℕ) (c : ℝ) (x : I → Fin m → ℝ) (y : J → Fin m → ℝ),
      let h := fun i j => f (l i) (p j)
      (commMatrix h).rank ≤ r ∧ Selection (stake K) h U T c x y ∧
      m ≤ r+1 ∧ (√((r:ℝ)+1))⁻¹ ≤ c ∧ productScale K 8 * c^2 < 1 ∧
      loss U T ≤ target d r ∧ 2^256 ≤ K ∧ r+1 ≤ K^q ∧
      0 < q ∧ (q:ℝ) ≤ 4002 * √(log ((r:ℝ)+1)) ∧
      SmallProducts q r U x ∧ SmallProducts q r T y := by
  obtain ⟨e,K,q,hk,hc',hq,hu,hE,hq',hl,H⟩ := forced hd hf hc
  obtain ⟨I,J,fi,fj,ni,nj,l,p,U,T,m,c,x',y',hr,h,hm,h₀,hsize,hp,hx,hy⟩ := H
  refine ⟨I,J,fi,fj,ni,nj,l,p,U,T,m,q,K,c,x',y',hr,h,hm,h₀,hp,?_,hk,hq,hq',hl,
    Tested.improve hE hk hq hu hx.many,Tested.improve hE hk hq hu hy.many⟩
  have hqk := ((Nat.le_mul_of_pos_left q (by decide : 0 < 2403)).trans hu).trans hE
  have hk' : 0 < K := by omega
  have h1 : 1 ≤ (K:ℝ) := by exact_mod_cast hk'
  have hs := stake_cap hk' hqk hq
  rw [Nat.cast_pow] at hs
  exact hsize.trans ((div_le_self (mul_nonneg
    (show 0 ≤ stake K by unfold stake; positivity)
    (Real.log_nonneg (by simp))) (by norm_num)).trans
    (hs.trans ((pow_le_pow_right₀ h1 (by decide)).trans hc')))

end LogRank.Canopy
