module

public import LogRank.CombinedTable

/-!
A single witness at each prescribed polylogarithmic scale.
Both the low-degree support estimate and the rank constraints
refer to the full Boolean table underlying the distribution.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Unified

open LogRank.Positive

def Family (t : ℕ) : Prop :=
  ∀ A p : ℕ, ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I)
    (g : I → I → Bool) (μ : I → I → ℝ) (H k : ℕ),
    quota A p (bitMatrix g).rank ≤ H ∧ Combined g μ H k t

theorem of_failure (t : ℕ) (hn : ¬ Claim) : Family t := by
  intro A p
  by_contra h
  apply hn
  apply PolyHalf.claim
  let c := (A+1)*(2^(t+1))^(p+1)
  let e := (t+1)*(p+1)
  refine ⟨3*2^38*c^10,e*10+1,fun R => ?_⟩
  let L := height R
  let n := (2*L)^t
  let H := (A+1)*(2*n*L)^(p+1)
  have hp : 0 < L := height_pos _
  have hk : 0 < n := pow_pos (Nat.mul_pos (by decide) hp) _
  have hh : 2*n*L ≤ H := by
    unfold H
    rw [pow_succ,← mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hv : H = c*L^e := by
    unfold H c e
    rw [show 2*n*L=(2*L)^(t+1) by rw [pow_succ]; unfold n; ring,
      mul_pow 2,mul_pow,pow_mul,mul_assoc]
  have hs : StableRule R H (effort H) := by
    intro X Y _ _ f hf hs
    by_contra! hr
    obtain ⟨I,_,_,g,he,hl,hg,hb,hu⟩ := guarded_power hs hr (height_mono hf) hk hh
    have ht : height (bitMatrix g).rank^t ≤ n^(t+1) := by
      apply (Nat.pow_le_pow_left hg t).trans
      rw [show 2*n*L=n*(2*L) by ring,mul_pow,pow_succ]
    obtain ⟨μ,hμ⟩ := build hb he hu hl ht
    exact h ⟨I,inferInstance,inferInstance,g,μ,H,n,
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg (p+1)),hμ⟩
  intro X Y _ _ f hf
  apply (hs.half _ _ f hf).mono le_rfl
  apply Nat.pow_le_pow_right (by decide)
  have h₁ : 2*H+1 ≤ 3*H := by
    have : 0 < 2*n*L := by positivity
    omega
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₁)).trans ?_
  apply le_of_eq
  unfold effort
  rw [hv,pow_succ (height R) (e*10),pow_mul]
  unfold L
  ring

theorem failure_iff_family (t : ℕ) : ¬ Claim ↔ Family t := by
  refine ⟨of_failure t,fun h hc => ?_⟩
  obtain ⟨A,p,he⟩ := claim_iff_menus.mp hc
  obtain ⟨I,_,_,g,μ,H,_,hq,hg⟩ := h A p
  have hh := (quota_size A p _).2.trans hq
  exact (symmetric_dual hg.symmetric).mpr
    ⟨μ,hg.nonnegative,hg.transpose,hg.probability,hg.smooth,hg.balanced⟩
    (edge_of_menus (he I I g) hg.guard.pos hh _)

end LogRank.Unified
