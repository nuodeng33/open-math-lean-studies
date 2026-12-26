module

public import RankCompetition.NR01.TransferScaleSelect
public import RankCompetition.NR01.TransferScalePositive

/-! A rank-three matrix over the real coefficient field with
a width-three nonnegative factorization and a private row has
a factorization over that field with exactly the same support. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Matrix
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer.Scale

variable {n d : ℕ} {M : Square d}

def Replacement (n : ℕ) (M : Square d) (U V : Frame d) :=
  ∃ u v : Frame d, M = (arrange u)ᵀ * arrange v ∧
    (∀ l i, Same (U l i) (u l i) ∧ RationalAt n (u l i)) ∧
    ∀ l j, Same (V l j) (v l j) ∧ RationalAt n (v l j)

lemma replace_profiles (hn : 0 < n) (U V x y : Frame d) (a : Profile 3)
    (hM : M = (arrange U)ᵀ * arrange V)
    (hk : ∀ i j, RationalAt n (M i j))
    (hu : ∀ l i, 0 ≤ U l i) (hv : ∀ l j, 0 ≤ V l j)
    (hA : Over n (x 0)) (ha : ∀ i, 0 < a i)
    (hx : Resolves U x a) (hy : Resolves V y (fun _ => 1)) :
    Replacement n M U V := by
  let B := formOf M hk
  have hl (i j) : B.form (x i) (unitAt j) = a i * V i j := resolve_left U V x a hM hx i j
  have hr (i j) : B.form (unitAt j) (y i) = U i j := resolve_right U V y hM hy j i
  have hf (i j) : B.form (x i) (y j) = if i = j then a i else 0 :=
    resolve_both U V x y a hM hx hy i j
  obtain ⟨z,w,h₁,h₂,h₃,h₄,h₅⟩ := B.maintain hn x y hA
    (fun i j => (hl _ _).symm ▸ mul_nonneg (ha i).le (hv i j))
    (fun i j => (hr _ _).symm ▸ hu i j) (fun i => by simpa [hf] using ha i)
    (fun i j h => by simp [hf,h])
  let u : Frame d := fun l i => B.form (unitAt i) (w l)/B.form (z l) (w l)
  let v : Frame d := fun l j => B.form (z l) (unitAt j)
  refine ⟨u,v,?_,?_,?_⟩
  · ext i j
    exact reproduce U V z w hM h₅ h₄ i j
  · intro l i
    have ht := h₃ l i
    rw [hr] at ht
    refine ⟨⟨div_nonneg ht.1 (h₄ _).le,?_⟩,rational_div hn
      (B.known _ _ (over_unit _ _) (h₁ _).2) (B.known _ _ (h₁ _).1 (h₁ _).2)⟩
    simp [u,(h₄ l).ne',ht.2]
  intro l j
  have ht := h₂ l j
  rw [hl] at ht
  exact ⟨⟨ht.1,ht.2.trans (by simp [(ha l).ne'])⟩,B.known _ _ (h₁ _).1 (over_unit _ _)⟩

theorem private_row (hn : 0 < n) (U V : Frame d)
    (hM : M = (arrange U)ᵀ * arrange V) (hr : M.rank = 3)
    (hk : ∀ i j, RationalAt n (M i j))
    (hu : ∀ l i, 0 ≤ U l i) (hv : ∀ l j, 0 ≤ V l j)
    {s : Fin d} (hs : 0 < U 0 s) (ht : ∀ i, i ≠ 0 → U i s = 0) :
    Replacement n M U V := by
  rw [hM] at hr
  have hl := Matrix.rank_mul_le_left (arrange U)ᵀ (arrange V)
  have hh := Matrix.rank_mul_le_right (arrange U)ᵀ (arrange V)
  rw [hr,Matrix.rank_transpose] at hl
  rw [hr] at hh
  have h₁ : (arrange U).rank = 3 := le_antisymm
    (by simpa using Matrix.rank_le_card_height (arrange U)) hl
  have h₂ : (arrange V).rank = 3 := le_antisymm
    (by simpa using Matrix.rank_le_card_height (arrange V)) hh
  obtain ⟨x,a,hx,ha,hx'⟩ := choose_first n U h₁ hs ht
  obtain ⟨y,hy⟩ := resolve V h₂
  exact replace_profiles hn U V x y a hM hk hu hv hx ha hx' hy

end RankCompetition.NR01.Transfer.Scale
