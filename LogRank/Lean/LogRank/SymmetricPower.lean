module

public import LogRank.RankRetention

/-!
Build a symmetric Boolean table with uniformly slow normalized
multiplication above degree one. The rank-loss test still applies
to arbitrary large row subsets of this one table.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dilute

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {n b m : ℕ}

theorem many_mirrors (hr : 3 ≤ (bitMatrix f).rank) (hn : 0 < n)
    (h : Keeps f m 1 (b+n)) (q : Keeps (Function.swap f) m 1 (b+n)) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (g : I → I → Bool),
      Function.swap g = g ∧ (bitMatrix g).rank = (bitMatrix f).rank ^ (2*n) ∧
        Keeps g m (2*n) b ∧ Universal g (2^n) (bitMatrix g).rank := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · subst n
      refine ⟨_,inferInstanceAs (Fintype (X × Y)),inferInstance,mirror f,
        symmetric f,?_,keeps_mirror h q,?_⟩
      · simpa only [Nat.mul_one] using rank_mirror f
      rw [Nat.zero_add,pow_one]
      exact mirror_bound f hr
    have hv : b+1+n = b+(n+1) := by omega
    rw [← hv] at h q
    obtain ⟨I,i,ni,g,hg,he,ht,hu⟩ := ih (b := b+1) (by omega) h q
    let G := table (mirror f) g
    refine ⟨_,inferInstanceAs (Fintype ((X × Y) × I)),inferInstance,G,?_,?_,?_,?_⟩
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

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem height_power {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    height (r^n) ≤ n*height r := by
  have hx := Nat.pow_lt_pow_left (lt_two_height r) hn.ne'
  rw [← pow_mul,Nat.mul_comm (height r)] at hx
  exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow (pow_pos hr n).ne' hx)

omit [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
theorem half_impossible {r s n : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n)
    (hx : 8*n*r ≤ 8*n*s+2*n*r) (hs : s ≤ (r+1)/2) : False := by
  have he : 8*s+2*r < 8*r := by omega
  exact (Nat.mul_lt_mul_of_pos_left he hn).not_ge (by
    rw [show n*(8*r) = 8*n*r by ring,show n*(8*s+2*r) = 8*n*s+2*n*r by ring]
    exact hx)

end LogRank.Dilute
