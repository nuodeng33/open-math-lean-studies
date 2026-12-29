module

public import RankCompetition.TR05.JetDuoOrbit
public import RankCompetition.TR05.JetClusterData

/-!
A two-square estimate for distributing the integer carry when the row widths vary.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Cluster
open Circuit Polynomial RankCompetition.TR05.Group
variable {I T A B : Type} {a b c p N d r : ℕ}
namespace Split
variable {l m v k q x y z h L M : ℕ}

/-- Successive pronic numbers cut out exactly the possible residuals. -/
theorem consecutive (x : ℕ) :
    ∃ m : ℕ, m^2 ≤ x+m ∧ x < m^2+m := by
  induction x with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ x ih =>
    obtain ⟨m,hm,hx⟩ := ih
    rcases (show x+1 ≤ m^2+m by omega).eq_or_lt with he | he
    · exact ⟨m+1,by nlinarith,by nlinarith⟩
    exact ⟨m,by omega,he⟩

/-- Use at most two nonsingleton blocks per source. The extra units in
a block of length l+1 cover the rounding error in a square contribution. -/
theorem two (hy : 1 ≤ y) (hl : y < (L+1)^2) (hm : L < M^2+M) :
    ∃ l m, 1 ≤ l ∧ l ≤ L ∧ m ≤ M ∧ l^2+m^2 ≤ y ∧ y < l^2+l+(m^2+m) := by
  let k := Nat.sqrt y
  have h₁ : k^2 ≤ y := by rw [sq];exact Nat.sqrt_le _
  have h₂ : y < (k+1)^2 := by rw [sq];exact Nat.lt_succ_sqrt _
  have hk : 1 ≤ k := by
    by_contra! h
    rw [show k=0 by omega] at h₂
    norm_num at h₂
    omega
  have h₃ : k ≤ L := by
    by_contra! h
    exact hl.not_ge ((Nat.pow_le_pow_left h 2).trans h₁)
  by_cases he : y < k^2+k
  · exact ⟨k,0,hk,h₃,Nat.zero_le _,by simpa,by simpa⟩
  let x := y-(k^2+k)
  have hx : x+(k^2+k)=y := Nat.sub_add_cancel (by omega)
  have hx' : x ≤ k := by nlinarith only [hx,h₂]
  obtain ⟨m,h₄,h₅⟩ := consecutive x
  have bound (t : ℕ) (ht : x < t^2+t) : m ≤ t := by
    by_contra! ht'
    nlinarith only [ht,h₄,show t+1≤m by omega]
  have hd := bound k (by nlinarith)
  exact ⟨k,m,hk,h₃,bound M (by omega),by omega,by omega⟩

end Split

end Cluster

end RankCompetition.TR05.Jet
