module

public import LogRank.BlockTwistBase

/-! The two diagonal bits and the row offset give eight classes per rectangle. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}

theorem expensive_core (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m)
    (u v : TwistInput n → Bool) (c : Bool) {k : ℕ} {I : Type} [Fintype I]
    (a : I → Square n) (ha : Function.Injective a)
    (hc : Covers (fun x y : I × Bool => twist B u v (a x.1,x.2) (a y.1,y.2)) c k) :
    2^(m*m) * Fintype.card I ≤ 8*k*Fintype.card (Square n) := by
  classical
  obtain ⟨L,R,h⟩ := hc
  let D (p : Fin k × Bool × Bool × Bool) := univ.filter fun x : I =>
    (x,p.2.1) ∈ L p.1 ∧ (x,p.2.2.1) ∈ R p.1 ∧ u (a x,p.2.1) = p.2.2.2
  have hd (p : Fin k × Bool × Bool × Bool) :
      2^(m*m)*(D p).card ≤ Fintype.card (Square n) := by
    refine twist_independent B hn hm u v a ha (D p)
      (s := p.2.1) (t := p.2.2.1) (b := p.2.2.2) (c := c) ?_ ?_
    · exact fun _ hx => (mem_filter.mp hx).2.2.2
    intro x hx y hy
    exact (h (x,p.2.1) (y,p.2.2.1)).mpr
      ⟨p.1,(mem_filter.mp hx).2.1,(mem_filter.mp hy).2.2.1⟩
  have he : univ ⊆ univ.biUnion D := by
    intro x _
    obtain ⟨s,t,hx⟩ := twist_on_diag B (by omega) u v (a x) c
    obtain ⟨i,hi,hj⟩ := (h (x,s) (x,t)).mp hx
    exact mem_biUnion.mpr ⟨(i,s,t,u (a x,s)),mem_univ _,mem_filter.mpr ⟨mem_univ _,hi,hj,rfl⟩⟩
  have hle : Fintype.card I ≤ ∑ p, (D p).card := by
    rw [← card_univ]
    exact (card_le_card he).trans card_biUnion_le
  apply (Nat.mul_le_mul_left _ hle).trans
  rw [mul_sum]
  apply (sum_le_sum (fun p _ => hd p)).trans
  rw [sum_const,card_univ,smul_eq_mul]
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  exact le_of_eq (by ring)

theorem expensive_both (B : Board n) (hn : n = 64*m) (hm : 16 ≤ m)
    (u v : TwistInput n → Bool) (c : Bool) {k : ℕ} (hc : Covers (twist B u v) c k) :
    2^(m*m) ≤ 8*k :=
  Nat.le_of_mul_le_mul_right
    (expensive_core B hn hm u v c id Function.injective_id hc) Fintype.card_pos

end LogRank.BlockLift
