module

public import LogRank.PeriodThin

/-! Thinning a sign family simultaneously for all subspaces, or exhibiting a rank drop. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

open Module
variable {h m c L : ℕ} {v : Y → Fin h → ℝ} {B S : Finset Y}
  {M : Matrix (Fin h) (Fin h) ℝ}

omit [Fintype Y] in
theorem Stage.start (hh : 0 < h) (hv : ∀ y ∈ B, ∀ i, (v y i)^2 = 1) :
    Stage v B m 0 B 1 := by
  refine ⟨Subset.rfl,by simp,?_,⟨0,by simp,by simp⟩,?_,?_⟩
  · intro x
    simp [test]
  · intro y hy
    rw [one_mulVec,sign_size hv _ hy]
    exact_mod_cast hh
  intro y hy
  rw [one_mulVec,sign_size hv _ hy,pow_zero,one_mul]

theorem prepare (hh : 0 < h) (hl : h < 2^L) (hv : ∀ y ∈ B, ∀ i, (v y i)^2 = 1)
    (hd : dimension v B = h) (m : ℕ) :
    ∃ S ⊆ B, B.card ≤ 2^(32*L*m) * S.card ∧
      (4 * dimension v S < 3*h ∨
        ∃ M : Matrix (Fin h) (Fin h) ℝ,
          (∀ y ∈ S, en (dir (M *ᵥ v y)) = 1) ∧ Thin m S (fun y => dir (M *ᵥ v y))) := by
  by_contra hn
  have hst (t : ℕ) (ht : t ≤ 32*L) : ∃ S M, Stage v B m t S M := by
    induction t with
    | zero => exact ⟨_,_,Stage.start hh hv⟩
    | succ t ih =>
      obtain ⟨S,M,a⟩ := ih (by omega)
      apply a.next
      intro hthin
      have hc := a.many.trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right m (by omega : t ≤ 32*L))))
      exact hn ⟨S,a.sub,hc,Or.inr ⟨M,fun y hy => dir_one (a.pos y hy),hthin⟩⟩
  obtain ⟨S,M,a⟩ := hst (32*L) le_rfl
  obtain ⟨k,hk,he⟩ := a.det
  exact hn ⟨S,a.sub,a.many,Or.inl (deficit hh hl hv hd a.sub a.short hk he a.small)⟩

end LogRank.Periods
