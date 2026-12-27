module

public import LogRank.HilbertHalving

/-! A deterministic two-way protocol from a single power, or from a
choice of powers on large pieces of all restrictions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open LogRankConjecture
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {l B j t : ℕ}

def bits (j t : ℕ) := 200032*(t+1)^2*2^j

theorem levels (j t : ℕ) : Cost j (4^(j+t)+1) (bits j t) := by
  induction t with
  | zero =>
    intro X Y _ _ f _ hf
    simpa only [bits,SparsePhase.work,Nat.zero_add,one_pow,mul_one] using SparsePhase.levels j X Y f hf
  | succ t ih =>
    by_cases hz : j+t=0
    · have hj : j=0 := by omega
      have ht : t=0 := by omega
      subst j
      subst t
      intro X Y _ _ f _ hf
      apply (computes_rank_succ _).weaken
      unfold bits
      norm_num at hf ⊢
      omega
    let R := 4^(j+(t+1))+1
    let q := (R+1)/2
    have hp : 4 ≤ 4^(j+t) := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 1 ≤ j+t)
    have hR : R = 4^(j+t)*4+1 := by unfold R; rw [← add_assoc,pow_succ]
    have hq : 4 ≤ q := by unfold q; omega
    have he : (q+1)/2=4^(j+t)+1 := by unfold q; omega
    have hl : Cost j ((q+1)/2) (bits j t) := he.symm ▸ ih
    have h₂ := half (t := t+1) hq (show q ≤ R by unfold q; omega) hl
    have h₁ := half (R := R) (t := t+1) (by omega) le_rfl h₂
    intro X Y _ _ f h hf
    apply (h₁ X Y f h hf).weaken
    unfold bits stepCost
    nlinarith only [Nat.zero_le (2^j),Nat.zero_le (t*2^j)]

theorem All.protocol (h : All f j) (hr : (bitMatrix f).rank ≤ 4^(j+t)+1) :
    Computes f (bits j t) := levels j t X Y f h hr

theorem power_protocol (hl : 0 < l) (hb : 0 < B)
    (hu : B*l ≤ 2^j) (hf : hilbert f l ≤ B^(l*2))
    (hr : (bitMatrix f).rank ≤ 4^(j+t)+1) :
    detCommComplexity f ≤ 200032*(t+1)^2*2^j :=
  ((Power.all (f := f) ⟨l,B,hl,hb,hu,hf⟩).protocol hr).cost_le

end LogRank.Correlation
