module

public import LogRank.MaskExpansion

/-! Both sides apply to the same multiplier. In particular the
rank of its product cannot collapse through cancellation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Masking

open ProductGrowth Relations Unified Exceptional Matrix Finset
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {M : Matrix X Y ℝ} {N : Matrix I J ℝ} {K H : ℕ}

theorem amplification (l : I → X) (r : J → Y)
    (hx : Expands M l K (space N)) (hy : Expands Mᵀ r K (space Nᵀ)) :
    K*M.rank*N.rank < K*(times (M.submatrix l r) N).rank + 4*M.rank*N.rank := by
  have hc := Nat.mul_le_mul_left K (joint M l r N)
  unfold Expands at hx hy
  rw [space_rank] at hx
  rw [space_rank,rank_transpose,rank_transpose] at hy
  nlinarith only [hx,hy,hc]

def On (M : Matrix X Y ℝ) (E : Space X) (F : Space Y)
    (A : Finset X) (D : Finset Y) (K : ℕ) : Prop :=
  let l := (Subtype.val : ↥A → X)
  let r := (Subtype.val : ↥D → Y)
  ∀ N : Matrix ↥A ↥D ℝ, 0 < N.rank →
    space N ≤ pull l E → space Nᵀ ≤ pull r F →
    Encoded (space N) K → Encoded (space Nᵀ) K →
    K*M.rank*N.rank < K*(times (M.submatrix l r) N).rank + 4*M.rank*N.rank

theorem paired {E : Space X} {F : Space Y} {A : Finset X} {D : Finset Y}
    (hx : Ready M E A K) (hy : Ready Mᵀ F D K) : On M E F A D K := by
  unfold On
  intro l r N hn hr hc h₁ h₂
  exact amplification l r (hx _ hr (by rwa [space_rank]) h₁)
    (hy _ hc (by rwa [space_rank,rank_transpose]) h₂)

def Screen (g : X → X → Bool) (H : ℕ) : Prop :=
  ∀ E F : Space X, dim E ≤ 2^capacity H → dim F ≤ 2^capacity H →
    ∃ A D, Almost A (2^toll H) ∧ Almost D (2^toll H) ∧ On (bitMatrix g) E F A D (budget H)

theorem select [Nonempty X] {g : X → X → Bool} (h : Guard g H) (hs : Function.swap g = g) :
    Screen g H := by
  intro E F he hf
  obtain ⟨A,_,ha,hA⟩ := reserve h E he
  obtain ⟨D,_,hd,hD⟩ := reserve h F hf
  have ht : (bitMatrix g)ᵀ = bitMatrix g := by
    change bitMatrix (Function.swap g) = _
    rw [hs]
  exact ⟨A,D,ha,hd,paired hA (by rwa [ht])⟩

end LogRank.Masking
