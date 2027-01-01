module

public import LogRank.CanopyEasyRestrictions

/-! A large communication lower bound forces a selected subtable on an injective restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyEasy

open Finset Real Matrix Compression Moment LogRankConjecture
open scoped Classical
variable {H X Y : Type} [Fintype H] [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {U V : Finset X} {T W : Finset Y}
    {x : X → H → ℝ} {y : Y → H → ℝ} {r n u : ℕ} {c L : ℝ}

variable {a b : ℕ} {M G : ℝ}

def Pulled (M G : ℝ) (r : ℕ) (f : X → Y → Bool) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
    (l : I ↪ X) (p : J ↪ Y),
      (commMatrix (fun i j => f (l i) (p j))).rank ≤ r ∧
      Side M G r (fun i j => f (l i) (p j))

omit [Fintype X] [Fintype Y] in
theorem Pulled.hard (h : Pulled M G r f) : Hard M G r := by
  obtain ⟨I,J,_,_,_,_,l,p,hr,hs⟩ := h
  exact ⟨I,J,inferInstance,inferInstance,inferInstance,inferInstance,
    fun i j => f (l i) (p j),hr,hs⟩

theorem inverse_bound (hc : 0 < c) (h : 1 ≤ G*c^2) (hb : G ≤ (b:ℝ)^2) :
    c⁻¹ ≤ (b:ℝ) := by
  have hsq : (c⁻¹)^2 ≤ G := by
    rw [inv_pow,← one_div,div_le_iff₀ (sq_pos_of_pos hc)]
    exact h
  exact le_of_sq_le_sq (hsq.trans hb) (Nat.cast_nonneg b)

theorem margin_dichotomy (hf : (commMatrix f).rank ≤ r)
    (hM : 0 < M) (hr : log ((r:ℝ)+1) ≤ L)
    (ha : M*L ≤ a) (hb : 0 < b) (hp : G ≤ (b:ℝ)^2) :
    detCommComplexity f ≤ SignTest.total b a r ∨ Pulled M G r f := by
  by_cases h : Pulled M G r f
  · exact Or.inr h
  left
  have hfit : Every f b a := by
    intro I J _ _ _ _ l p
    let g (i : I) (j : J) := f (l i) (p j)
    have hg : (commMatrix g).rank ≤ r :=
      (Matrix.rank_submatrix_le (commMatrix f) l p).trans hf
    obtain ⟨U,T,d,c,x,y,hs,hd,hc,hl⟩ := Canopy.select hM hg
    have h₁ : 1 ≤ G*c^2 := by
      by_contra! he
      exact h ⟨I,J,inferInstance,inferInstance,inferInstance,inferInstance,l,p,hg,
        U,T,d,c,x,y,hs,hd,hc,hl,he⟩
    exact piece hs.toFit hl hM hr ha (inverse_bound hs.pos h₁ hp)
  have hsize : (bitMatrix f).rank ≤ 2^(height r)+1 := by
    rw [matrix_eq] at hf
    exact hf.trans ((lt_two_height r).le.trans (Nat.le_succ _))
  exact (restricted_levels hb a (height r) _ _ f hfit hsize).cost_le

end LogRank.CanopyEasy
