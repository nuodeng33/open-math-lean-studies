module

public import LogRank.GridSharp

/-! For every fixed k the clique size can be lowered by a factor
of (n+1)^(2k), subject to rounding the side parameter up. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grid

open Finset LogRank.Positive Correlation
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {n m k D R : ℕ}

variable {A t : ℕ}

def ScaleTest (k : ℕ) : Prop :=
  ∃ A t : ℕ, ∀ R : ℕ, 0 < R → ∃ n : ℕ, 0 < n ∧ n ≤ A*height R^t ∧
    CliqueAt R (target R ((n+1)^k)) n

theorem GraphTest.scale_test (e : GraphTest) (k : ℕ) : ScaleTest k := by
  obtain ⟨A,t,h⟩ := e
  refine ⟨A,t,fun R hR => ?_⟩
  obtain ⟨n,hp,hn,hc⟩ := h R
  exact ⟨n,hp,hn,CliqueAt.mono hc (target_mono hR _)⟩

def coefficient (A k : ℕ) := 5*(16*(A+1)+5)+400000*(A+1)^k+4

theorem scale_bound (hn : n ≤ A*height R^t) (k : ℕ) :
    sharp R (n+1) ((n+1)^k) ≤ coefficient A k * height R^(max (t+2) (t*k)) := by
  let p := max (t+2) (t*k)
  let h := height R
  have hp : 1 ≤ h := height_pos R
  have hh (i j : ℕ) (he : i ≤ j) : h^i ≤ h^j := Nat.pow_le_pow_right hp he
  have hx : n+1 ≤ (A+1)*h^t := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add hn (one_le_pow₀ hp)
  have he : overhead R (n+1) ≤ (16*(A+1)+5)*h^(t+1) := by
    have hy := hx.trans (Nat.mul_le_mul_left _ (hh t (t+1) (by omega)))
    have ht : h ≤ h^(t+1) := by simpa using hh 1 (t+1) (by omega)
    change 16*(n+1)+4+h ≤ (16*(A+1)+5)*h^(t+1)
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  have ha : 5*h*overhead R (n+1) ≤ 5*(16*(A+1)+5)*h^p := by
    apply (Nat.mul_le_mul_left (5*h) he).trans
    apply le_trans _ (Nat.mul_le_mul_left _ (hh (t+2) p (le_max_left _ _)))
    rw [show t+2=t+1+1 by omega,pow_succ _ (t+1)]
    exact le_of_eq (by ring)
  have hb : (n+1)^k ≤ (A+1)^k*h^p := by
    apply (Nat.pow_le_pow_left hx k).trans
    rw [mul_pow,← pow_mul]
    exact Nat.mul_le_mul_left _ (hh _ _ (le_max_right _ _))
  have hc := Nat.mul_le_mul_left 400000 hb
  have hu : 1 ≤ h^p := one_le_pow₀ hp
  change 5*h*overhead R (n+1)+400000*(n+1)^k+4 ≤ coefficient A k * h^p
  rw [coefficient,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 400000]
  omega

theorem ScaleTest.claim (e : ScaleTest k) : Claim := by
  obtain ⟨A,t,h⟩ := e
  refine claim_iff_polyCost.mpr ⟨coefficient A k,max (t+2) (t*k),fun X Y _ _ f => ?_⟩
  let r := (bitMatrix f).rank
  by_cases hr : 0 < r
  · obtain ⟨n,_,hn,hg⟩ := h r hr
    exact (hg.sharp (by positivity) X Y f le_rfl).weaken (scale_bound hn k)
  apply (computes_rank_succ f).weaken
  have hb := Nat.le_mul_of_pos_right (coefficient A k)
    (show 0 < height r ^ max (t+2) (t*k) by exact pow_pos (height_pos _) _)
  apply le_trans _ hb
  change r+1 ≤ coefficient A k
  unfold coefficient
  omega

theorem claim_iff_scale (k : ℕ) : Claim ↔ ScaleTest k :=
  ⟨fun h => (claim_iff_graph.mp h).scale_test k,ScaleTest.claim⟩

end LogRank.Grid
