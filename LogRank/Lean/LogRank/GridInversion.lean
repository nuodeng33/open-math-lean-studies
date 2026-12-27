module

public import LogRank.RankRamseyCriterion
public import LogRank.SparseIteration

/-! Separate the side parameter D of the square test from the
ambient rank bound. Inverting the sample estimate directly gives
a rectangle of controlled area and error 1/(2D). -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

def SquareAt (R D n : ℕ) : Prop :=
  ∀ g : Fin (2^n) → Fin (2^n) → Bool, (bitMatrix g).rank ≤ R →
    HasSquare g (side D n)

theorem SquareAt.extract (e : SquareAt R D n) (hd : 0 < D) (hn : 0 < n)
    (hf : (bitMatrix f).rank ≤ R) :
    ∃ (A : Finset X) (B : Finset Y) (b : Bool), A.Nonempty ∧ B.Nonempty ∧
      Fintype.card X * Fintype.card Y ≤ 2^(16*n)*(A.card*B.card) ∧
      SparsePhase.SparseAt (block f A B) b D := by
  have hw : ¬ ∀ b, DenseErrors f b D n := by
    intro h
    obtain ⟨l,r,he⟩ := sample h hd hn
    exact he (e _ ((rank_pullInputs f l r).trans hf))
  unfold DenseErrors at hw
  push Not at hw
  obtain ⟨b,A,B,ha,hb,hu,hv⟩ := hw
  refine ⟨A,B,b,ha,hb,?_,to_sparse hd ha hb (hu.trans_eq ?_)⟩
  · rw [frac,frac,div_mul_div_comm,scale,inv_pow,← pow_mul,show 4*n*4=16*n by ring,
      inv_eq_one_div,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm
        ((A.card:ℝ)*B.card)] at hv
    exact_mod_cast hv.le
  unfold floorRate
  rw [← div_eq_mul_inv,inv_eq_one_div]
  field_simp
  ring

theorem SquareAt.direct (e : SquareAt R D n) (hd : 0 < D) (hn : 0 < n)
    (hf : (bitMatrix f).rank ≤ R) (ht : R ≤ 2*D) :
    SignTest.Patch f R (16*n) := by
  obtain ⟨A,B,b,_,_,hs,he⟩ := e.extract hd hn hf
  refine ⟨A,B,b,hs,?_⟩
  rw [SparsePhase.SparseAt,SparsePhase.count_inside,Fintype.card_coe,Fintype.card_coe] at he
  exact (Nat.mul_le_mul_right _ ht).trans he

theorem SquareAt.patch (e : SquareAt R D n) (hd : 0 < D) (hn : 0 < n)
    (hf : (bitMatrix f).rank ≤ R) {j : ℕ} (hj : R+1 ≤ D*4^j) :
    SignTest.Patch f R (16*n + SparsePhase.areaCost j) := by
  obtain ⟨A,B,b,ha,hb,hs,he⟩ := e.extract hd hn hf
  let _ := ha.to_subtype
  let _ := hb.to_subtype
  have hh : (bitMatrix (block f A B)).rank ≤ R :=
    (rank_pullInputs _ (Subtype.val : ↥A → X) (Subtype.val : ↥B → Y)).trans hf
  obtain ⟨S,T,h₁,h₂⟩ := SparsePhase.finish he hh hd hj
  rw [Fintype.card_coe,Fintype.card_coe] at h₁
  refine ⟨ambient S,ambient T,b,?_,?_⟩
  · rw [stable_ambient_card,stable_ambient_card,pow_add,mul_assoc]
    exact hs.trans (Nat.mul_le_mul_left _ h₁)
  rw [SignTest.miss_ambient,stable_ambient_card,stable_ambient_card]
  exact h₂

end LogRank.Grid
