module

public import LogRank.SharedClique

/-! A single common-clique assertion at a given number of layers
supplies one rectangle at every rank up to the cap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

variable {t s N : ℕ}

theorem Shared.not_dense (e : Shared R t n (side D n)) (hd : 0 < D)
    (hn : 0 < n) (ht : 0 < t) (hf : (bitMatrix f).rank ≤ R) :
    ¬ ∀ b, DenseErrors f b D n := by
  intro h
  obtain ⟨z,hz⟩ := DenseErrors.sample_many h hd hn ht
  obtain ⟨a,ha⟩ := e.forces hf z
  exact hz a ha

theorem Shared.extract (e : Shared R t n (side D n)) (hd : 0 < D) (hn : 0 < n)
    (ht : 0 < t) (hf : (bitMatrix f).rank ≤ R) :
    ∃ (A : Finset X) (B : Finset Y) (b : Bool), A.Nonempty ∧ B.Nonempty ∧
      Fintype.card X * Fintype.card Y ≤ 2^(16*n)*(A.card*B.card) ∧
      SparsePhase.SparseAt (block f A B) b D := by
  have hw := e.not_dense hd hn ht hf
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

theorem Shared.protocol (e : Shared R t n (side D n)) (hd : 0 < D) (hn : 0 < n)
    (ht : 0 < t) (hc : R ≤ 2*D) : AllBelow R (depth R (16*n)) := by
  apply AtCap.protocol
  intro X Y _ _ _ _ f hf
  obtain ⟨A,B,b,_,_,hs,he⟩ := e.extract hd hn ht hf
  refine ⟨A,B,b,hs,?_⟩
  rw [SparsePhase.SparseAt,SparsePhase.count_inside,Fintype.card_coe,Fintype.card_coe] at he
  exact (Nat.mul_le_mul_right _ hc).trans he

def layers (C R : ℕ) := 16*C*R

theorem log_side {C : ℕ} (hC : 0 < C) (R n : ℕ) :
    (layers C R * n)/C = side R n := by
  rw [show layers C R*n = C*side R n by unfold layers side; ring]
  exact Nat.mul_div_cancel_left _ hC

theorem at_log {C : ℕ} (hC : 0 < C) (hR : 0 < R) (hn : 0 < n)
    (e : Shared R (layers C R) n (layers C R*n/C)) :
    AllBelow R (depth R (16*n)) := by
  rw [log_side hC] at e
  exact e.protocol hR hn (by unfold layers; positivity) (by omega)

end LogRank.Grid
