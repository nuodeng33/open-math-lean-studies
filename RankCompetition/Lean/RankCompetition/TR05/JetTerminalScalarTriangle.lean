module

public import RankCompetition.TR05.JetTerminalScalarBand

/-!
Elimination of the two possible adjacent entries along each scalar residue.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal.Scalar

variable {N u k L : ℕ}

variable {F : ℕ → ℝ}

/-- A directly observed coefficient can depend only on a later directly
observed coefficient. The band convention includes the last residue of k. -/
theorem Equations.forward (eqs : Equations N u k L F)
    (hu : 1 ≤ u) (hk : u < k) (hm : N*u+1 ≤ k*L)
    (hz : ∀ n, N*u ≤ n → F n = 0)
    {j n : ℕ} (h : Band k j n) (ha : n < base u k j + k) : F n = 0 := by
  suffices ∀ t n j, N*u ≤ n+t → Band k j n → n < base u k j+k → F n = 0 from
    this (N*u) n j (by omega) h ha
  intro t
  induction t with
  | zero =>
    intro n _ ht _ _
    exact hz n (by omega)
  | succ t ih =>
    intro n j ht hb htop
    by_cases ho : n < N*u
    · have hbase := hb.origin u
      let i := n-base u k j
      have he : base u k j+i = n := Nat.add_sub_of_le hbase
      have hi : i < k := by omega
      have hr : j ≠ 0 ∨ i+1 < k := by
        by_cases hj : j = 0
        · subst j
          have hb' : n+1 < k := by simpa using hb.2
          right
          omega
        · exact Or.inl hj
      have hrow := eqs j i (hb.label ho hm) (by omega) hi hr
      rw [he] at hrow
      split_ifs at hrow with hlow
      · have hs := base_step hu hk j
        have hn := ih (n+k) (j+1) (by omega) hb.step (by omega)
        simpa only [hn,add_zero] using hrow
      · simpa only [add_zero] using hrow
    · exact hz n (by omega)

/-- An omitted coefficient occurs as the second term of an equation
with a strictly smaller coefficient. -/
theorem Equations.vanish (eqs : Equations N u k L F)
    (hu : 1 ≤ u) (hk : u < k) (hm : N*u+1 ≤ k*L)
    (hz : ∀ n, N*u ≤ n → F n = 0) (n : ℕ) : F n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases ho : n < N*u
    · let j := (n+1)/k
      have hb : Band k j n := band_div (by omega) n
      by_cases htop : n < base u k j + k
      · exact eqs.forward hu hk hm hz hb htop
      have hnear : n+1 < j*k+k := by simpa only [Nat.succ_mul] using hb.2
      have hbase := base_lower hu k j
      let i := n-(base u k j+k)
      have he : base u k j+i+k = n := by unfold i; omega
      have hi : i+1 < u := by omega
      have hrow := eqs j i (hb.label ho hm) (by omega) (by omega) (Or.inr (by omega))
      rw [ite_eq_left hi,he,ih (base u k j+i) (by omega),zero_add] at hrow
      exact hrow
    · exact hz n (by omega)

end RankCompetition.TR05.Jet.Terminal.Scalar
