module

public import LogRank.VineyardSpread

/-! A uniform robust obstruction for the entire affine Boolean slice. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Real
open scoped Classical
open Matrix Compression LogRankConjecture
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {D n k : ℕ} {r δ θ : ℝ} {z : X → I → ℝ}



variable {S T : Finset X} {H : Matrix X J ℝ} {f : X → ℝ}

private theorem three {w c a b : ℝ} (h : 1 ≤ |w-c|) :
    1 ≤ 3 * (a^2 + b^2 + (w-(c+a+b))^2) := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 2
  rw [sq_abs] at he
  linarith only [he,sq_nonneg (a-b),sq_nonneg (a-(w-(c+a+b))),sq_nonneg (b-(w-(c+a+b)))]

omit [Fintype X] in
private theorem combine (t : Finset X) (f g l : X → ℝ) (c α β : ℝ)
    (h : ∀ x ∈ t, 1 ≤ |f x - c|)
    (hg : ∑ x ∈ t, (g x)^2 ≤ α * t.card)
    (hl : ∑ x ∈ t, (l x)^2 ≤ β * t.card) :
    (t.card:ℝ) ≤ 3*((α+β)*t.card + ∑ x ∈ t, (f x-(c+g x+l x))^2) := by
  have hp : (∑ _x ∈ t, (1:ℝ)) ≤
      ∑ x ∈ t, 3*((g x)^2+(l x)^2+(f x-(c+g x+l x))^2) :=
    sum_le_sum fun x hx => three (h x hx)
  rw [sum_const,nsmul_eq_mul,mul_one,← mul_sum,sum_add_distrib,sum_add_distrib] at hp
  linarith only [hp,hg,hl]

def error (S : Finset X) (f g : X → ℝ) : ℝ := ∑ x ∈ S, (f x - g x)^2

private theorem bill {N t E R L : ℝ} (hn : 0 < N) (ht : 0 < t)
    (hE : 0 ≤ E) (h : N ≤ R*t) (hu : t ≤ 3*(L*t+E)) :
    N ≤ 3*(L*N+R*E) := by
  apply le_of_mul_le_mul_left _ ht
  linarith only [mul_le_mul_of_nonneg_left hu hn.le,mul_le_mul_of_nonneg_right h hE]

theorem Prepared.robust [Nonempty X] (h : Prepared z D r θ S)
    (ht : T ⊆ S) (he : Exposes (augmented z) S T)
    (hh : ∀ x y, |(H*Hᵀ) x y| ≤ envelope D θ z x y) (a : I → ℝ) (u : J → ℝ)
    (c : ℝ) (hf : ∀ x ∈ T, 1 ≤ |f x - c|) :
    (Fintype.card X:ℝ)*loss z S T ≤ 3 *
      ((9/8*θ^4*en a + rate θ (loss z S T)*en u) * ((Fintype.card X:ℝ)*loss z S T) +
       8*r * error S f (fun x => c + z x ⬝ᵥ a + (H *ᵥ u) x)) := by
  have hk : 0 < loss z S T := sub_pos.mpr (Nat.cast_lt.mpr he.decrease)
  have hS := (h.chosen.support h.pos ht he).1
  have hT : 0 < (T.card:ℝ) := by
    obtain ⟨_,_,⟨x,hx,hne⟩,hu⟩ := he
    exact_mod_cast card_pos.mpr (show T.Nonempty from ⟨x,hu x hx hne⟩)
  have hL := h.linear hS a
  have hH := h.response ht he hh u
  rw [mul_right_comm _ _ (en a)] at hL
  rw [mul_right_comm _ _ (en u)] at hH
  have hh' := combine T f (fun x => z x ⬝ᵥ a) (H *ᵥ u) c _ _ hf hL hH
  refine bill (by positivity) hT
    (sum_nonneg fun _ _ => sq_nonneg _) (h.cut ht hk).1 ?_
  exact hh'.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _))) (by norm_num))

end LogRank.Vineyard
