module

public import LogRank.ProjectionPiece

/-!
Only the current rank bound enters a step. Recalibrating after
two successive halvings avoids summing the largest cost at every
level of the protocol.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.OrthogonalBound

open SignTest

variable {R B d : ℕ}

theorem halve (hr : 4 ≤ R) (hb : 2*(R+1) ≤ B^2) :
    StripStep R ((R+1)/2) (2^charge 1 B R) := by
  intro X Y _ _ f hf
  have hp : 0 < B := by
    by_contra! h
    have : B = 0 := by omega
    simp [this] at hb
  apply SignTest.direction hr hf hp
  intro A D ha hd
  let _ := ha.to_subtype
  exact piece (block f A D) ((rank_pullInputs f (Subtype.val : ↥A → X)
    (Subtype.val : ↥D → Y)).trans hf) hb

theorem phase (hr : 4 ≤ R) (hb : 2*(R+1) ≤ B^2)
    (next : AllBelow ((R+1)/2) d) : AllBelow R (allowance 1 B R+d) := by
  apply (halve hr hb).compute (Nat.two_pow_pos _) _ next
  rw [allowance,pow_add]
  exact Nat.mul_le_mul_left _ (lt_two_height _)

def work (j : ℕ) := 4096*(j+1)*2^j

theorem phase_cost (j R : ℕ) (hr : R ≤ 4^(j+1)+1) :
    allowance 1 (2^(j+2)) R ≤ 2048*(j+2)*2^j := by
  have hu : height R ≤ 2*(j+1)+2 := by
    have he : 4^(j+1) = 2^(2*(j+1)) := (pow_mul 2 2 (j+1)).symm
    rw [he] at hr
    exact (height_mono hr).trans (height_level _)
  have hp : 1 ≤ 2^j := Nat.two_pow_pos _
  have hh := Nat.mul_le_mul_left (2^j) hu
  have ht := Nat.le_mul_of_pos_left (height R) hp
  unfold allowance charge exponent
  rw [pow_add 2 j 2]
  nlinarith only [hu,hp,hh,ht,Nat.zero_le (2^j*j),Nat.zero_le j]

theorem levels (j : ℕ) : AllBelow (4^j+1) (work j) := by
  induction j with
  | zero =>
    intro X Y _ _ f hf
    apply (computes_rank_succ _).weaken
    unfold work
    omega
  | succ j ih =>
    by_cases hz : j=0
    · subst j
      intro X Y _ _ f hf
      apply (computes_rank_succ _).weaken
      unfold work
      norm_num at hf ⊢
      omega
    let R := 4^(j+1)+1
    let q := (R+1)/2
    let B := 2^(j+2)
    have hp : 4 ≤ 4^j := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 1 ≤ j)
    have hR : R = 4^j*4+1 := by rw [← pow_succ]
    have hq : 4 ≤ q := by unfold q; omega
    have he : (q+1)/2=4^j+1 := by unfold q; omega
    have hB : B^2 = 4^j*16 := by
      unfold B
      rw [← pow_mul,Nat.mul_comm _ 2,pow_mul,pow_add]
      rfl
    have hl : AllBelow ((q+1)/2) (work j) := he.symm ▸ ih
    have h₂ := phase (B := B) hq (by omega) hl
    have h₁ := phase (B := B) (R := R) (by omega) (by omega) h₂
    have hc₁ : allowance 1 B R ≤ 2048*(j+2)*2^j := phase_cost j R le_rfl
    have hc₂ : allowance 1 B q ≤ 2048*(j+2)*2^j :=
      phase_cost j q (show q ≤ R by unfold q; omega)
    intro X Y _ _ f hf
    apply (h₁ X Y f hf).weaken
    unfold work
    rw [pow_succ]
    nlinarith only [hc₁,hc₂,Nat.zero_le (2^j*j),Nat.zero_le (2^j)]

end LogRank.OrthogonalBound
