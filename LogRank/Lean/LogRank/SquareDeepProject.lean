module

public import LogRank.SquareDeepPad

/-! The measured projection can be compressed. It need not remain idempotent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression
open scoped Classical

variable {Z X : Type} [Fintype Z] {j d D : ℕ}

theorem deeper_snapshot (h : j ≤ d) (hd : d ≤ D) (v : Key Z D → ℝ) :
    keyPad Z h * hankel (truncate (h.trans hd) v) =
      (snapshot hd v - snapshot hd (above j v)) * keyPad Z h := by
  ext a b
  rw [keyPad_right,Matrix.sub_apply]
  by_cases ha : a.val.length ≤ j
  · let i : Key Z j := ⟨a.val,ha⟩
    have he : a = embed Z h i := rfl
    rw [he]
    have hm : (keyPad Z h * hankel (truncate (h.trans hd) v)) (embed Z h i) b =
        hankel (truncate (h.trans hd) v) i b := by
      simp [Matrix.mul_apply,keyPad]
    rw [hm]
    have hx := congrArg (fun M : Op Z j => M i b) (snapshot_diff (h.trans hd) v)
    rw [Matrix.sub_apply] at hx
    change _ = snapshot (h.trans hd) v i b - snapshot (h.trans hd) (above j v) i b
    linarith only [hx]
  have hm : (keyPad Z h * hankel (truncate (h.trans hd) v)) a b = 0 := by
    rw [Matrix.mul_apply]
    apply sum_eq_zero
    intro i _
    have hi : a ≠ embed Z h i := fun he => ha (he.symm ▸ i.property)
    simp [keyPad,hi]
  rw [hm]
  symm
  apply sub_eq_zero.mpr
  let u := embed Z hd a
  let w := embed Z hd (embed Z h b)
  change hankel v u w = hankel (above j v) u w
  simp only [hankel,of_apply]
  split
  · rfl
  rcases le_or_gt (u.val.length+w.val.length) D with he|he
  · have heq (t : Key Z D → ℝ) : ((merge Z D)ᵀ *ᵥ t) (u,w) = t (Jet.append u w he) :=
      merge_read u w he t
    rw [heq,heq,above,ite_eq_left]
    simp only [Jet.append,List.length_append]
    exact lt_of_lt_of_le (show j < u.val.length from lt_of_not_ge ha) (Nat.le_add_right _ _)
  rw [merge_zero_long _ _ he,merge_zero_long _ _ he]

theorem squeeze_residual (h : j ≤ d) (hd : d ≤ D) (hd' : d+d ≤ D)
    (z : X → Z → ℝ) (x : X) {v : Key Z D → ℝ} (hv : v ∈ space z x) :
    let M := hankel (truncate (h.trans hd) v)
    M - squeeze h (F z x) * M =
      (keyPad Z h)ᵀ * (1-F (d := d) z x) * (-(snapshot hd (above j v))) * keyPad Z h := by
  intro M
  have hp : F z x * snapshot hd v = snapshot hd v :=
    snapshot_preserved hd hd' (fun i => z i-z x) hv (clean_fixed z x)
  have he : M = (keyPad Z h)ᵀ * (keyPad Z h * M) := by
    rw [← Matrix.mul_assoc,keyPad_norm,Matrix.one_mul]
  unfold squeeze
  rw [Matrix.mul_assoc _ (keyPad Z h) M]
  conv_lhs => lhs; rw [he]
  have hm : keyPad Z h * M = (snapshot hd v - snapshot hd (above j v)) * keyPad Z h :=
    deeper_snapshot h hd v
  rw [hm]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.mul_neg,
    ← Matrix.mul_assoc,Matrix.neg_mul]
  rw [Matrix.mul_assoc _ (F z x) (snapshot hd v),hp]
  abel

theorem squeeze_close (h : j ≤ d) (hd : d ≤ D) (hd' : d+d ≤ D)
    (z : X → Z → ℝ) (x : X) {v : Key Z D → ℝ} (hv : v ∈ space z x)
    {ε : ℝ} (ht : (D+1)*en (above j v) ≤ ε^2) :
    let M := hankel (truncate (h.trans hd) v)
    Cost (M - squeeze h (F z x) * M) (ε^2) := by
  intro M
  rw [squeeze_residual h hd hd' z x hv]
  have hh : Cost (-(snapshot hd (above j v))) (ε^2) := by
    apply (mass_cost _).weaken
    rw [show Angle.mass (-(snapshot hd (above j v))) = Angle.mass (snapshot hd (above j v))
      by simp only [Angle.mass_sum,Matrix.neg_apply,neg_sq]]
    exact ((snapshot_mass _ _).trans (hankel_mass _)).trans ht
  have hu := keyPad_short Z h
  have hc := cost_one (deep_comp hu.trans (F_orth (d := d) z x))
  simpa only [one_mul,mul_one] using
    (hc.comp hh zero_le_one).comp (cost_one hu) (by positivity)

end LogRank.Square
