module

public import LogRank.LookupValue

/-! Removing the inequality on the packing numbers from
the common tests would leave a genuine gap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Corners

open Finset Real Saddle Paths
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {F : Matrix X Y ℝ} {f : X → Y → Bool} {b : Bool} {T : Potential X Y}
    {z : ℝ} {m n k h d : ℕ} {x x' : X} {y y' : Y}

open scoped Classical

variable {r : ℕ} {L : Set (Vec r)} {p p' q q' : Vec r}

theorem raw_far (hm : 3 ≤ m) (hz : 0 < z) (ht : z ≤ step (8*m+1)) (b : Bool) :
    Far lookup b (raw (8*m+1)) z (2^m) := by
  have h₁ := ht.trans (step_range _).2
  obtain ⟨S,hs,he⟩ := pack hm
  refine .inl ⟨0,S.image (extend b),?_,?_,?_⟩
  · rwa [card_image_of_injective _ (extend_inj _)]
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact extend_pin b x
  intro i hi j hj hn
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  apply lt_of_lt_of_le _ (raw_gap ⟨hz.le,by linarith⟩ _ _ _)
  rw [extend_dist]
  have hh := he x hx y hy (fun h => hn (congrArg _ h))
  have hu := (rate_large hm).trans_le
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (rate_nn _))
  have hv := mul_lt_mul_of_pos_right hu (show 0 < 2*(1-z) by linarith)
  linarith only [mul_lt_mul_of_pos_right hv hz,mul_le_mul_of_nonneg_right h₁ hz.le,hz]

theorem scale_pack (A p : ℕ) :
    ∃ m : ℕ, 3 ≤ m ∧ A*height (8*m+1)^p < m := by
  obtain ⟨k₀,hk,he⟩ := FourTree.beats_polynomial (x := 1) (y := 2) (by decide)
    (by decide) (A*6^p+1) p
  let k := k₀+2
  have hv : 2 ≤ k := by unfold k;omega
  have ht := he k (by unfold k;omega)
  rw [one_pow,mul_one,Nat.succ_mul] at ht
  have hh : 8*2^k+1 ≤ 2^(k+4) := by
    rw [pow_add 2 k 4]
    have := Nat.two_pow_pos k
    omega
  have hu : height (8*2^k+1) ≤ 6*k := by
    have hs := height_mono hh
    rw [show height (2^(k+4)) = k+4+1 by rw [height,Nat.log_pow (by decide)]] at hs
    omega
  refine ⟨2^k,(show 3 ≤ 2^2 by decide).trans (Nat.pow_le_pow_right (by decide) hv),?_⟩
  have hi := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hu p)
  rw [mul_pow,← Nat.mul_assoc] at hi
  have hp := Nat.one_le_pow p k (by omega)
  omega

theorem no_uniform_raw (A p : ℕ) :
    ∃ r : ℕ, (bitMatrix (lookup (r := r))).rank = r ∧
      Ready lookup (raw r) (64*scale r) ∧ Invariant (bitMatrix lookup) (raw r) ∧
      ∀ b z, 0 < z → z ≤ step r → Far lookup b (raw r) z (2^(A*height r^p)) := by
  obtain ⟨m,hm,he⟩ := scale_pack A p
  refine ⟨8*m+1,lookup_rank _,raw_ready _,raw_invariant _,fun b z hz hs => ?_⟩
  have hu := raw_far hm hz hs b
  rcases hu with ⟨y,S,hk,hS,hp⟩|⟨x,S,hk,hS,hp⟩
  · exact .inl ⟨y,S,(Nat.pow_le_pow_right (by decide) he.le).trans_lt hk,hS,hp⟩
  exact .inr ⟨x,S,(Nat.pow_le_pow_right (by decide) he.le).trans_lt hk,hS,hp⟩

end LogRank.Corners
