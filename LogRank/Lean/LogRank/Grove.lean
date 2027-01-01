module

public import LogRank.GroveCost

/-! A polynomial communication threshold forces persistent tensor suppression on both sides of a genuine subtable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grove

open Finset Real
open scoped Classical
open Matrix Moment Compression Canopy
variable {H J X Y Z I : Type} [Fintype H] [Fintype J] [Fintype Z]
  {U V : Finset X} {T : Finset Y} {x : X → H → ℝ} {η ε L c : ℝ}
  {s : Finset I} {v : I → H → ℝ} {m n k b r : ℕ}


open LogRankConjecture
variable {f : X → Y → Bool} {y : Y → H → ℝ} {a d t u : ℕ}

variable [Fintype X] [Fintype Y]

theorem hard (hd : 2 ≤ d) (hf : (commMatrix f).rank ≤ r)
    (hc : limit a d r < detCommComplexity f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (l : I ↪ X) (p : J ↪ Y) (U : Finset I) (T : Finset J)
      (n : ℕ) (c : ℝ) (x : I → Fin n → ℝ) (y : J → Fin n → ℝ),
      let h := fun i j => f (l i) (p j)
      let t := reserve a r
      let m := steps d t
      (commMatrix h).rank ≤ r ∧ Selection (price d t) h U T c x y ∧
      n ≤ r+1 ∧ (√((r:ℝ)+1))⁻¹ ≤ c ∧ (8*(d:ℝ)^2)^2 * c^2 < 1 ∧
      loss U T ≤ price d t * log ((r:ℝ)+1) / 2 ∧
      0 < m ∧ m ≤ 2*t ∧ (m:ℝ) ≤ (t:ℝ)/log (d:ℝ) + 1 ∧
      Strong m a r U x ∧ Strong m a r T y := by
  have ht := positive a r
  have hp : 0 < price d (reserve a r) := by unfold price; positivity
  obtain ⟨I,J,fi,fj,ni,nj,l,p,U,T,m,c,x',y',hr,h,hm,h₀,hsize,hc'⟩ :=
    CanopyEasy.force hf hp (height_log r) (charge a d r)
      (by positivity) (square a d r) (lt_of_le_of_lt (protocol_price hd) hc)
  obtain ⟨hm₁,hm₂,hm₃,_⟩ := steps_bounds hd ht
  exact ⟨I,J,fi,fj,ni,nj,l,p,U,T,m,c,x',y',hr,h,hm,h₀,hc',hsize,hm₁,hm₂,hm₃,
    strengthen hd (separated hd ht hc'.le h.left h.rows),
    strengthen hd (separated hd ht hc'.le h.right h.cols)⟩

end LogRank.Grove
