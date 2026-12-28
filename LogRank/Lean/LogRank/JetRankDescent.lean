module

public import LogRank.JetRankSketch

/-! Dyadic descent can start from a supplied sketch instead of an ambient dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

open Compression
variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J] [Nonempty X]
  {v : X → I → ℝ} {w : X → J → ℝ} {a b : ℝ} {p k : ℕ}

theorem descent_of_sketch (hv : ∀ i, en (v i) = 1) (hw : ∀ i, en (w i) = 1)
    (hb : 2 ≤ b) (ha : 0 < a)
    (hinit : Sketch (sideBySide v w (256*p)) (a^(256*p)) (1/2^p))
    (hs : ∀ j < k, stage v w b (replication p j)) :
    Sketch (sideBySide v w (256*replication p k)) (quota a b p k) (tolerance p k) := by
  induction k with
  | zero =>
    rw [quota_initial]
    rw [show replication p 0 = p by simp [replication],tolerance,pow_zero]
    exact hinit
  | succ j ih =>
    have h0 := ih (fun i hi => hs i (by omega))
    have hp : 0 < b := by linarith only [hb]
    have hn := h0.next hv hw (hs j (by omega)) (quota_positive ha hp p j)
      (by positivity : 0 < 1/b^replication p j)
    rw [quota_change _ _ _ _ hp] at hn
    rw [replication_add,Nat.mul_add]
    exact hn.enlarge (tolerance_step p j hb)

theorem missing_of_sketch (hv : ∀ i, en (v i) = 1) (hw : ∀ i, en (w i) = 1)
    (hb : 8 ≤ b) (hk : 0 < k) (hp : 5*k+3 ≤ p) (ha : 0 < a)
    (hinit : Sketch (sideBySide v w (256*p)) (a^(256*p)) (1/2^p))
    (hd : a^256 ≤ b^(9*k)) : ∃ j < k, ¬stage v w b (replication p j) := by
  by_contra! hs
  have hh := (descent_of_sketch hv hw (by linarith : 2 ≤ b) ha hinit hs).lower
    (pair_unit hv hw)
  linarith only [hh,quota_final hb (by omega : 0 < p) hk hd,tolerance_final hp]

def RankRoom (r n : ℕ) : Prop :=
  8 ≤ n ∧ ∃ k : ℕ, 0 < k ∧ 2^k ≤ n ∧ rankPrice r n ^ 256 ≤ (n:ℝ)^(9*k)

variable {H L K Y : Type} [Fintype H] [Fintype L] [Fintype K]
  {V : Finset Y} {Q : Matrix K (H × L) ℝ} {r n : ℕ}

theorem no_witness_rank (hd : RankRoom r n) (hV : V.Nonempty)
    (hQ : Contractive Q) (hm : Angle.mass Q ≤ r)
    (C : CrossWitness Q ((n:ℝ)^64) (n:ℝ)⁻¹ V) : False := by
  obtain ⟨hn,k,hk,he,ha⟩ := hd
  have : Nonempty V := hV.coe_sort
  have hr : (0:ℝ) < r := (witness_mass_pos C (Classical.choice hV.coe_sort)).trans_le hm
  have hn' : 0 < n := by omega
  obtain ⟨h₀,h₁⟩ := powers_range hn he
  have hi := witness_sketch C hn' hm (256*n^3)
  have ht : n^3 ≤ 256*n^3 := Nat.le_mul_of_pos_left _ (by decide)
  have hi' := hi.enlarge
    (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2^(n^3))
      (pow_le_pow_right₀ (by norm_num) ht))
  obtain ⟨j,hj,hbad⟩ := missing_of_sketch (v := C.v) (w := C.w) C.left C.right
    (by exact_mod_cast hn) hk h₀ (by unfold rankPrice; positivity) hi' ha
  exact hbad (detector_stage C hQ hn (h₁ j hj.le).1 (h₁ j hj.le).2)

end LogRank.Jet
