module

public import LogRank.FlipTestSevere
public import LogRank.EitherMenu

/-! The original log-rank statement is equivalent to finding one successful deletion and one short pair of private tags. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FlipTest

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally PairedSample
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

/-- The choice of color may vary with the rank cap. The length
and color are chosen before the table. Any one effective change suffices. -/
def Test :=
  ∃ A p : ℕ, ∀ r : ℕ, ∃ (a : ℕ) (c : Bool),
    2*(height r+6) ≤ a ∧ a ≤ A*height r^p ∧
    ∀ F : Fin (2^a) → Fin (2^a) → Bool, (commMatrix F).rank ≤ r →
    (∀ i, F i i = c) →
      ∃ (S T : Finset (Fin (2^a))), 7*2^a ≤ 8*S.card ∧ 7*2^a ≤ 8*T.card ∧
        ∃ (H : Grid (a/2)) (u : ↥S → Fin (2^(a/2))) (v : ↥T → Fin (2^(a/2))),
          detCommComplexity (mask (Subtable.cut F S T) H u v) ≤ a

theorem forward (h : Claim) : Test := by
  obtain ⟨A,p,hp⟩ := claim_iff_polyCost.mp h
  refine ⟨A+14,p+1,fun r => ?_⟩
  let a := (A+14)*height r^(p+1)
  have hs := height_pos r
  have he : height r ≤ height r^(p+1) := by
    simpa using Nat.pow_le_pow_right hs (Nat.le_add_left 1 p)
  have hl : 2*(height r+6) ≤ a := by
    unfold a
    rw [add_mul]
    omega
  refine ⟨a,false,hl,le_rfl,fun F hf _ => ?_⟩
  rw [matrix_eq] at hf
  have ht : detCommComplexity F ≤ a :=
    (hp _ _ F).cost_le.trans (Nat.mul_le_mul (Nat.le_add_right _ _)
      ((Nat.pow_le_pow_left (height_mono hf) _).trans (Nat.pow_le_pow_right hs (Nat.le_succ _))))
  let U : Finset (Fin (2^a)) := univ
  have hu : 7*2^a ≤ 8*U.card := by simp [U]
  let i : Fin (2^(a/2)) := ⟨0,Nat.two_pow_pos _⟩
  refine ⟨U,U,hu,hu,fun _ _ => false,fun _ => i,fun _ => i,?_⟩
  have hh := (((computes_iff _).mpr ht).pullInputs (Subtype.val : U → _) (Subtype.val : U → _)).cost_le
  have hz : mask (Subtable.cut F U U) (fun _ _ => false)
      (fun _ => i) (fun _ => i) = Subtable.cut F U U := by
    funext x y
    simp [mask]
  rw [hz]
  exact hh

theorem cover_of_test {c : Bool} (ha : 2*(height r+6) ≤ a)
    (ht : ∀ F : Fin (2^a) → Fin (2^a) → Bool, (commMatrix F).rank ≤ r →
      (∀ i, F i i = c) → ¬ Durable F (a/2))
    [Fintype X] [Fintype Y] {f : X → Y → Bool}
    (hr : (commMatrix f).rank ≤ r) : Covers f c (2^bits a) := by
  by_contra hc
  have he : r+1 ≤ 2^height r := lt_two_height r
  have hh : r ≤ 2^a :=
    (Nat.le_succ r).trans (he.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨l,e,hd,hu⟩ := from_cover hr hh hc
  refine ht _ ((rank_pullInputs _ l e).trans hr) hd
    (hu.deletions (by omega) (by omega) ?_)
  apply (Nat.mul_le_mul_left _ he).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem backward (h : Test) : Claim := by
  obtain ⟨A,p,h⟩ := h
  apply Panels.claim_iff_either.mpr
  refine ⟨33*A+58,p,fun X Y _ _ f => ?_⟩
  let r := (bitMatrix f).rank
  obtain ⟨a,c,ha,hh,ht⟩ := h r
  have hs : ∀ F : Fin (2^a) → Fin (2^a) → Bool, (commMatrix F).rank ≤ r →
      (∀ i, F i i = c) → ¬ Durable F (a/2) := by
    intro F hf hg hd
    obtain ⟨S,T,hS,hT,H,u,v,hv⟩ := ht F hf hg
    exact Nat.not_succ_le_self _ ((hd S T hS hT H u v).symm.trans_le hv)
  have hc := cover_of_test ha hs (f := f) (by rw [matrix_eq])
  refine ⟨c,(covers_iff_menu _ _ (Nat.two_pow_pos _)).mp
    (hc.mono (Nat.pow_le_pow_right (by decide) ?_))⟩
  have he : 1 ≤ height r^p := one_le_pow₀ (height_pos _)
  change bits a ≤ (33*A+58)*height r^p
  rw [bits,add_mul,mul_assoc]
  omega

theorem claim_iff_test : Claim ↔ Test := ⟨forward,backward⟩

end LogRank.FlipTest
