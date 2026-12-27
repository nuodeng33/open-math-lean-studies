module

public import LogRank.ProductSupport

/-! Support, strip rank and growth estimates on the same tensor power. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Unified

open Dilute

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {n b m d q₀ : ℕ}

theorem mirrors_with_support (hx : Spread f d q₀) (hy : Spread (Function.swap f) d q₀)
    (hr : 3 ≤ (bitMatrix f).rank) (hn : 0 < n)
    (h : Keeps f m 1 (b+n)) (q : Keeps (Function.swap f) m 1 (b+n)) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (g : I → I → Bool),
      Function.swap g = g ∧ (bitMatrix g).rank = (bitMatrix f).rank ^ (2*n) ∧
        Keeps g m (2*n) b ∧ Universal g (2^n) (bitMatrix g).rank ∧
        Spread g d (2*n*q₀) := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      refine ⟨_,inferInstanceAs (Fintype (X × Y)),inferInstance,mirror f,
        symmetric f,?_,keeps_mirror h q,?_,?_⟩
      · simpa only [Nat.mul_one] using rank_mirror f
      · rw [Nat.zero_add,pow_one]
        exact mirror_bound f hr
      rw [Nat.zero_add,Nat.mul_one,two_mul]
      exact hx.mirror hy
    have hv : b+1+n = b+(n+1) := by omega
    rw [← hv] at h q
    obtain ⟨I,i,ni,g,hg,he,ht,hu,hv'⟩ := ih (b := b+1) (by omega) h q
    let G := table (mirror f) g
    refine ⟨_,inferInstanceAs (Fintype ((X × Y) × I)),inferInstance,G,?_,?_,?_,?_,?_⟩
    · change table (Function.swap (mirror f)) (Function.swap g) = table (mirror f) g
      rw [symmetric,hg]
    · unfold G
      rw [rank_table,rank_mirror,he,← pow_add,show 2+2*n=2*(n+1) by omega]
    · have hm : b+1+1 ≤ b+1+n := by omega
      have ha := (keeps_mirror (b := b+1) (h.weaken hm) (q.weaken hm)).product ht
      rw [show 2+2*n=2*(n+1) by omega] at ha
      exact ha
    · unfold G
      rw [rank_table,pow_succ']
      exact (mirror_bound f hr).product hu
    · rw [show 2*(n+1)*q₀ = q₀+q₀+2*n*q₀ by ring]
      exact (hx.mirror hy).product hv'

end LogRank.Unified
