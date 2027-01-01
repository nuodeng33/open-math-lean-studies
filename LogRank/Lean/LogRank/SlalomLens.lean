module

public import LogRank.SlalomRank

/-! The one-sided detector supplies every stage of asymmetric descent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Slalom

open Finset Matrix Jet Moment Compression
open scoped Classical

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}
    {d t b e k q p j E F : ℕ}

theorem stage (C : Lens.Left.Witness Q d t V) (hQ : Contractive Q)
    (h : MatchScale.Room d e b) (ht : t = b^(8*d)) (hj : 0 < j) (hu : j ≤ t) :
    Stage C.v C.w (MatchScale.length d) b (d*(t^d)^2*j) := by
  have hR := Frost.raise_base h ((Frost.power_ge h).trans_eq ht.symm)
  have ht₀ := hR.pos
  let a := (t^d)^2*j
  have ha : (t^d)^2 ≤ a := Nat.le_mul_of_pos_right _ hj
  have ha₁ : (a:ℝ) ≤ (t:ℝ)^(2*d+1) := by
    have hx : a ≤ t^(2*d+1) := by
      rw [pow_succ, Nat.mul_comm 2 d, pow_mul]
      exact Nat.mul_le_mul_left _ hu
    exact_mod_cast hx
  rw [Nat.mul_assoc d]
  obtain ⟨P,hP⟩ := Frost.smooth_exists ht₀ Q d a
  obtain ⟨M,hM⟩ := shrink_exists Pᵀ (by unfold Frost.slack; positivity : 0 < Frost.slack (d*a))
  refine ⟨M, hM.short, ?_, ?_⟩
  · have hh (i : V) :
        en (pair (power C.v (MatchScale.length d) (d*a) i)
             (power C.w (MatchScale.length d) (d*a) i) -
             M *ᵥ pair (power C.v (MatchScale.length d) (d*a) i)
             (power C.w (MatchScale.length d) (d*a) i)) ≤ 2/2^(d*a) := by
      obtain ⟨z,hz⟩ := Lens.Left.paired_fit C hQ hR ha hP i
      exact (hM.approx _ z).trans hz
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) fun i _ => hh i
  apply le_of_mul_le_mul_left _ hM.pos
  have hh := Lens.Left.independent C hQ h ht hP (lt_of_lt_of_le (by positivity) ha) ha₁
  rw [mul_comm _ (Frost.slack (d*a)), mul_assoc] at hh
  apply le_trans _ hh
  simp only [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  have hu := hM.output
    (pair (mono (C.v i) (MatchScale.length d*(d*a))) (mono (C.w j) (MatchScale.length d*(d*a))))

  rw [transpose_transpose] at hu
  exact hu

theorem stages (C : Lens.Left.Witness Q d t V) (hQ : Contractive Q)
    (h : MatchScale.Room d e b) (ht : t = b^(8*d)) (hk : 0 < k) (hq : k^q ≤ t) :
    ∀ i < q, Stage C.v C.w (MatchScale.length d) b (d*(t^d)^2*k^i) :=
  fun _ hi => stage C hQ h ht (by positivity)
    ((Nat.pow_le_pow_right hk hi.le).trans hq)

end LogRank.Slalom
