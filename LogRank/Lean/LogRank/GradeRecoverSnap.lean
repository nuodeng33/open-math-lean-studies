module

public import LogRank.GradeRecoverWatch

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Equiv Finset Matrix Jet Compression Square
open scoped Classical

variable {Z X : Type} [Fintype Z] {d D j G : ℕ} {w : Z → ℕ}

theorem broad_snapshot (hw : RangeOK w G) (h : j ≤ d) (hd : d ≤ D) (hd' : d+d ≤ D)
    (z : X → Z → ℝ) (x : X) {v : Key Z D → ℝ}
    (hv : v ∈ broad w (2*(j*G)) z x) (b : Key Z j) :
    (snapshot hd v).col (embed Z h b) ∈ pos w (j*G) z x := by
  obtain ⟨u,hu,he⟩ := hv
  have hp : F z x * snapshot hd u = snapshot hd u :=
    snapshot_preserved hd hd' (fun i => z i-z x) hu (clean_fixed z x)
  have hs := (mem_positive z x).mp (F_identity hp (embed Z h b))
  refine ⟨⟨_,hs.1,?_⟩,?_⟩
  · intro a ha
    let A := embed Z hd a
    let B := embed Z hd (embed Z h b)
    have hl : A.val.length + B.val.length ≤ D :=
      (Nat.add_le_add a.property (b.property.trans h)).trans hd'
    have hc : wt w (Jet.append A B hl) ≤ 2*(j*G) := by
      unfold wt
      rw [Jet.append,List.map_append,List.sum_append]
      change wt w a + wt w b ≤ 2*(j*G)
      have := grade_short hw b
      omega
    change hankel v A B = hankel u A B
    simp only [hankel,of_apply]
    have hq (t : Key Z D → ℝ) :
        ((merge Z D)ᵀ *ᵥ t) (A,B) = t (Jet.append A B hl) := merge_read A B hl t
    rw [hq,hq,he _ hc]
  · change hankel v (empty Z D) (embed Z hd (embed Z h b)) = 0
    exact hankel_empty _ _

theorem broad_preserved (hw : RangeOK w G) (h : j ≤ d) (hd : d ≤ D) (hd' : d+d ≤ D)
    (z : X → Z → ℝ) (x : X) {v : Key Z D → ℝ}
    (hv : v ∈ broad w (2*(j*G)) z x) :
    F₀ w (j*G) z x * snapshot hd v * keyPad Z h = snapshot hd v * keyPad Z h := by
  ext a b
  rw [keyPad_right,keyPad_right]
  exact congrFun (F₀_fix _ _ _ _ (broad_snapshot hw h hd hd' z x hv b)) a

theorem broad_residual (hw : RangeOK w G) (h : j ≤ d) (hd : d ≤ D) (hd' : d+d ≤ D)
    (z : X → Z → ℝ) (x : X) {v : Key Z D → ℝ}
    (hv : v ∈ broad w (2*(j*G)) z x) :
    let M := hankel (truncate (h.trans hd) v)
    M - squeeze h (F₀ w (j*G) z x) * M =
      (keyPad Z h)ᵀ * (1-F₀ (d := d) w (j*G) z x) *
        (-(snapshot hd (above j v))) * keyPad Z h := by
  intro M
  have hp := broad_preserved hw h hd hd' z x hv
  have he : M = (keyPad Z h)ᵀ * (keyPad Z h * M) := by
    rw [← Matrix.mul_assoc,keyPad_norm,Matrix.one_mul]
  unfold squeeze
  rw [Matrix.mul_assoc _ (keyPad Z h) M]
  conv_lhs => lhs; rw [he]
  have hm : keyPad Z h * M = (snapshot hd v - snapshot hd (above j v)) * keyPad Z h :=
    deeper_snapshot h hd v
  rw [hm]
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_neg,
    Matrix.mul_assoc,Matrix.neg_mul]
  rw [Matrix.mul_assoc] at hp
  rw [hp]
  abel

theorem broad_close (hw : RangeOK w G) (h : j ≤ d) (hd : d ≤ D) (hd' : d+d ≤ D)
    (z : X → Z → ℝ) (x : X) {v : Key Z D → ℝ}
    (hv : v ∈ broad w (2*(j*G)) z x) {ε : ℝ} (ht : (D+1)*en (above j v) ≤ ε^2) :
    let M := hankel (truncate (h.trans hd) v)
    Cost (M - squeeze h (F₀ w (j*G) z x) * M) (ε^2) := by
  intro M
  rw [broad_residual hw h hd hd' z x hv]
  have hh : Cost (-(snapshot hd (above j v))) (ε^2) := by
    apply (mass_cost _).weaken
    rw [show Angle.mass (-(snapshot hd (above j v))) = Angle.mass (snapshot hd (above j v))
      by simp only [Angle.mass_sum,Matrix.neg_apply,neg_sq]]
    exact ((snapshot_mass _ _).trans (hankel_mass _)).trans ht
  have ho : Moment.Contractive (1-F₀ (d := d) w (j*G) z x) := by
    intro v
    rw [Moment.test,sub_mulVec,one_mulVec]
    exact proj_residual (F₀_symm ..) (F₀_idem ..) v
  have hu := keyPad_short Z h
  have hc := cost_one (deep_comp hu.trans ho)
  simpa only [one_mul,mul_one] using
    (hc.comp hh zero_le_one).comp (cost_one hu) (by positivity)

end LogRank.Grade
