module

public import LogRank.CanopyBounds
public import LogRank.CanopyEasy

/-! Failure at a given protocol cost forces both tensor bounds on a genuine restriction of the input. -/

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

def Required (f : X → Y → Bool) (K n e q r : ℕ) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
    (l : I ↪ X) (p : J ↪ Y) (U : Finset I) (T : Finset J)
    (d : ℕ) (c : ℝ) (x : I → Fin d → ℝ) (y : J → Fin d → ℝ),
    let h := fun i j => f (l i) (p j)
    (commMatrix h).rank ≤ r ∧ Selection (stake K) h U T c x y ∧
    d ≤ r+1 ∧ (√((r:ℝ)+1))⁻¹ ≤ c ∧
    loss U T ≤ stake K * log ((r:ℝ)+1) / 2 ∧ productScale K n * c^2 < 1 ∧
    Bounds K n e q (radius K c) U x ∧ Bounds K n e q (radius K c) T y

variable [Fintype X] [Fintype Y]

theorem protocol_or_tests (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (hn : 1 ≤ n) (hq : r+1 ≤ K^q) (hf : (commMatrix f).rank ≤ r)
    (ha : stake K * log ((r:ℝ)+1) ≤ (a:ℝ)) (h₀ : 0 < b)
    (hp : productScale K n ≤ (b:ℝ)^2) :
    detCommComplexity f ≤ SignTest.total b a r ∨ Required f K n e q r := by
  have hk := hb.pos
  by_cases hc : detCommComplexity f ≤ SignTest.total b a r
  · exact Or.inl hc
  have hm : 0 < stake K := by unfold stake; positivity
  obtain ⟨I,J,fi,fj,ni,nj,l,p,U,T,m,c,x',y',hh,hs,hd,hc',hl,hg⟩ :=
    CanopyEasy.force hf hm le_rfl ha h₀ hp (lt_of_not_ge hc)
  have hH : Fintype.card (Fin m) ≤ K^q := (Fintype.card_fin _).trans_le (hd.trans hq)
  exact Or.inr ⟨I,J,fi,fj,ni,nj,l,p,U,T,m,c,x',y',hh,hs,hd,hc',hl,hg,
    both_rates hK he hb hs.pos hn hg.le hH hs.row hs.left hs.rows,
    both_rates hK he hb hs.pos hn hg.le hH hs.col hs.right hs.cols⟩

end LogRank.Canopy
