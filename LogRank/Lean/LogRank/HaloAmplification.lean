module

public import LogRank.HaloDegree
public import LogRank.HaloSeed
public import LogRank.HaloNormalize

/-! All column signs act on two fixed lists of unit vectors. The width is controlled by actual spaces of column products. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Real
open scoped Classical
open Matrix LogRankConjecture
variable {X Y I J : Type} {n d r : ℕ} {f : X → Y → Bool}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

open Module

theorem rank_of_columns [Fintype X] (U : Submodule ℝ (X → ℝ))
    (h : ∀ i, E.col i ∈ U) : E.rank ≤ finrank ℝ U := by
  rw [← finrank_span_range_col]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact h i

theorem amplify [Fintype X] [Fintype Y] [Nonempty Y] (f : X → Y → Bool)
    (hr : (commMatrix f).rank ≤ r) (hd : 0 < d) :
    ∃ (n m : ℕ) (z : X → Fin n → ℝ) (u : X → Fin m → ℝ)
      (L : Y → Matrix (Fin m) (Fin n) ℝ),
      n ≤ finrank ℝ (degree f d) ∧ m ≤ finrank ℝ (degree f (d-1)) ∧
      n ≤ count r d ∧ m ≤ count r (d-1) ∧
      Reads f z u L (price (r+1) 1 d) ∧ (∀ i, z i ⬝ᵥ z i = 1) ∧
      (∀ j, (fun i => u i j) ∈ degree f (d-1)) ∧
      price (r+1) 1 d = (((r:ℝ)+2)^d + r^d) / ((r+2)^d - r^d) ∧
      price (r+1) 1 d ≤ 1 + (r:ℝ) / d := by
  obtain ⟨E,h,he,hc,_⟩ := seed f hr
  have ha : (1:ℝ) ≤ (r:ℝ)+1 := by simp
  have ho := odd_pos zero_lt_one ha hd
  have diag := diagonals he (O := full X) (b := 1) (fun _ => rfl) d
  have cols := shells_col hc d
  obtain ⟨z,u,L,ht,hz,hu⟩ := (h.shells_joint d).normalize (ho.trans_le (even_ge_odd ha d)) ho
    (fun i => (diag i).1) (fun i => (diag i).2) (degree f (d-1)) (fun i => (cols i).2)
  obtain ⟨hn,hm⟩ := shells_width hr hc d
  exact ⟨_,_,z,u,L,rank_of_columns _ (fun i => (cols i).1),
    rank_of_columns _ (fun i => (cols i).2),hn,hm,ht,hz,hu,price_closed r d,price_nat r hd⟩

end LogRank.Halo
