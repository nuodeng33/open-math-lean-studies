module

public import TrialLaw

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Trials
variable {q : ℕ} {T : Design m q} {V U C : Dict (Ambient n) m}

theorem ray {r : ℝ} (hr : 0 < r) (w : Dir (Ambient n)) :
    direction (r • (w:Ambient n)) = (w:Ambient n) := by
  simp only [direction,norm_smul,unit_norm,mul_one,Real.norm_eq_abs,abs_of_pos hr,
    inv_smul_smul₀ hr.ne']

theorem fits (hl : 0 < lam) {y : Ambient n} {z : Code m} {M : ℝ}
    (hz : 0 ≤ z) (hfit : fit C z = y) (hM : mass z ≤ M) :
    loss lam y C ≤ lam * M := by
  refine (loss_le hl hz).trans ?_
  simpa [cost,hfit] using mul_le_mul_of_nonneg_left hM hl.le

theorem stores (hl : 0 < lam) (hl' : lam < 1) {w : Dir (Ambient n)} (i : Fin m)
    (hi : C i = w) : loss lam (w:Ambient n) C ≤ lam := by
  have h := high_single (U:=C) (y:=(w:Ambient n)) hl (by simpa using hl') i (by simp [hi,direction])
  rw [h.2,unit_norm,radial_high hl'.le]
  nlinarith

theorem joint_excess (hl : 0 < lam) (hu : Optimal lam (law T V) U)
    {B : ℝ} (hsolo : ∑ i, loss lam (V i:Ambient n) C ≤ B)
    (hc : ∀ s, ∃ j, (C j:Ambient n) = direction (joint T V s)) (k : Fin q) :
    T.b * (loss lam (joint T V k) U - radial lam ‖joint T V k‖) ≤ T.a * B := by
  have he := hu C
  rw [obj _ _ _ hl,obj _ _ _ hl] at he
  simp_rw [show ∀ s, loss lam (joint T V s) C = radial lam ‖joint T V s‖ from
    fun s => (radial_iff hl).mpr fun _ => hc s] at he
  have hs := Finset.single_le_sum (f:=fun s => loss lam (joint T V s) U -
    radial lam ‖joint T V s‖) (fun i _ => sub_nonneg.mpr (radial_bound hl)) (Finset.mem_univ k)
  rw [Finset.sum_sub_distrib] at hs
  have hn : 0 ≤ ∑ i, loss lam (V i:Ambient n) U :=
    Finset.sum_nonneg fun _ _ => loss_nonneg hl
  apply le_trans (mul_le_mul_of_nonneg_left hs T.bpos.le)
  linarith [mul_nonneg T.apos.le hn,mul_le_mul_of_nonneg_left hsolo T.apos.le]

/-- At the specified joint observation, every minimizing code activates
    a column strictly inside the cap. The witness is therefore live. -/
theorem force (hl : 0 < lam) (hu : Optimal lam (law T V) U)
    {B : ℝ} (hsolo : ∑ i, loss lam (V i:Ambient n) C ≤ B)
    (hc : ∀ s, ∃ j, (C j:Ambient n) = direction (joint T V s)) (k : Fin q)
    {w : Dir (Ambient n)} {d r : ℝ} (hw : joint T V k = r • (w:Ambient n))
    (hr : 0 < r) (hd : 0 < d) (hd' : d ≤ 1) (hlr : lam ≤ d*r)
    (hbudget : T.a * B < T.b * (lam * (1/d-1) * (r-lam*(1+1/d)/2))) :
    ∃ j, Live lam (law T V) U j ∧ d < ⟪(w:Ambient n),(U j:Ambient n)⟫ := by
  have hb := joint_excess hl hu hsolo hc k
  rw [hw,norm_smul,unit_norm,mul_one,Real.norm_eq_abs,abs_of_pos hr] at hb
  obtain ⟨z,hz⟩ := min_exists hl (joint T V k) U
  have hg (j) (hj : 0 < z j) : Live lam (law T V) U j :=
    (discrete_live (obs T V) (table T) U j).mpr ⟨.inr k,by rw [point]; exact T.bpos,z,hz,hj⟩
  by_contra! hn
  rw [hw] at hz
  have h := directional_bound hl hd hz.1 (fun j hj => by
    rw [ray hr]; exact hn j (hg j hj))
  rw [hz.2,norm_smul,unit_norm,mul_one,Real.norm_eq_abs,abs_of_pos hr] at h
  rw [← directional_gap hd hd' hl hlr] at hbudget
  exact hbudget.not_ge ((mul_le_mul_of_nonneg_left (sub_le_sub h le_rfl) T.bpos.le).trans hb)

theorem proximity {w u : Dir (Ambient n)} {d ε : ℝ}
    (h : d < ⟪(w:Ambient n),(u:Ambient n)⟫) (he : 0 < ε)
    (hd : 2-2*d ≤ ε^2) : ‖(u:Ambient n)-(w:Ambient n)‖ < ε := by
  have hh := norm_sub_sq_real (u:Ambient n) (w:Ambient n)
  rw [unit_norm,unit_norm,real_inner_comm] at hh
  nlinarith

theorem misses {w u : Dir (Ambient n)} {ε c : ℝ}
    (h : ‖(u:Ambient n)-(w:Ambient n)‖ < ε) (i : Dir (Ambient n))
    (hd : ⟪(w:Ambient n),(i:Ambient n)⟫ ≤ c-ε) :
    ⟪(u:Ambient n),(i:Ambient n)⟫ < c := by
  have h' := cs ((u:Ambient n)-(w:Ambient n)) (i:Ambient n)
  rw [inner_sub_left,unit_norm] at h'
  linarith

theorem excludes (j : Fin m) {ε : ℝ}
    (h : ∀ i, ⟪(U j:Ambient n),(V i:Ambient n)⟫ < 1-ε) : ¬ Recovers V U ε := by
  rintro ⟨τ,hτ⟩
  obtain ⟨i,rfl⟩ := τ.surjective j
  exact (h i).not_ge (hτ i)

#print axioms force
end Trials
end Dictionary
