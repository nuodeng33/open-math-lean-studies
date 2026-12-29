module

public import LogRank.BlockCommColumns

/-! The number of shared coordinates is the only alphabet charge, even for distinct row recursions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockComm

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad ColumnCost
variable {s t l α β ρ γ : ℝ}

variable [Fintype I] [Fintype X] [Fintype Y] {f : X → Y → Bool}
 {a : X → I → ℝ} {B : Y → I → ℝ}

variable [Fintype U] {p z : X → U → ℝ} {x : X}

omit [Fintype I] in
theorem portfolio (hz : ∀ i, p i ⬝ᵥ p i = 1) (hp : Fintype.card U ≤ 2^d)
    (hh : Fintype.card X*Fintype.card Y ≤
      2^q*∑ x, (univ.filter fun y => ∃ w, Works f p x y w).card) :
    Portfolio f q 8 d := by
  let G (x : X) := univ.filter fun y => ∃ w, Works f p x y w
  have h (y : Y) (x : X) (hy : y ∈ G x) : ∃ w, Works f p x y w := (mem_filter.mp hy).2
  choose! W hw using h
  refine ⟨U,inferInstance,Matrix.of p,fun y => Matrix.of (W y),G,fun x => (hz x).le,?_,hh,?_⟩
  · intro x y hy
    have ha := hw y x hy
    exact ⟨ha.1,ha.2.1,ha.2.2⟩
  rw [← card_univ,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ _ => (rank_mul_le_left _ _).trans
    ((rank_le_card_width _).trans hp)

omit [Fintype I] [Fintype U] in
theorem Available.pay (ha : Available f h k q) (hk : 0 < k) :
    Portfolio f (q+1) 8 (bits h k) := by
  obtain ⟨I,_,a,B,H,hg⟩ := ha
  obtain ⟨Z,_,p,b,hp⟩ := BlockQuad.make H.unit
    (by simp : (1:ℝ) ≤ h+1) (rate_ok hk).1 (rate_slots hk h) h
  apply portfolio hp.unit (hp.size.trans_le (H.width _))
  let T := univ.filter fun x => Solves a x k
  let g (x : X) := (univ.filter fun y => ∃ w, Works f p x y w).card
  have hh : T.card * Fintype.card Y ≤ 2*∑ x, g x := by
    rw [← smul_eq_mul,← sum_const, mul_sum]
    apply le_trans _ (sum_le_sum_of_subset (subset_univ T))
    exact sum_le_sum fun x hx => columns H hk hp (mem_filter.mp hx).2
  refine (Nat.mul_le_mul_right _ hg).trans ?_
  rw [mul_assoc,pow_succ,mul_assoc]
  exact Nat.mul_le_mul_left _ hh

end LogRank.BlockComm
