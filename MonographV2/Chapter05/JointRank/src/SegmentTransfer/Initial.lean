import SegmentTransfer.Drives

/-! Transfer of a single template determinant to all copy instances. The
same pair of internal control arrays drives every output of an instance. -/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
open Polynomial Circuit Segment TemplateCore TemplateVerify
noncomputable section

variable {m : ℕ} {i : Fin 8} {spec : TemplateSpec}

def laneShift (r : Fin (M m i)) (u : Fin (J m i)) := r.val + u.val * M m i

def liftLane (r : Fin (M m i)) (u : Fin (J m i)) (p : ℝ[X]) : ℝ[X] :=
  X ^ laneShift r u * compXpow p (M₀ m i)

lemma lane_lt (r : Fin (M m i)) (u : Fin (J m i)) : laneShift r u < M₀ m i := by
  have h := Nat.mul_le_mul_right (M m i) u.isLt
  rw [Nat.succ_mul] at h
  unfold laneShift M₀
  unfold M at *
  omega

lemma liftLane_coeff (h : Setup m i) (r : Fin (M m i)) (u : Fin (J m i)) (p : ℝ[X]) (d : ℕ) :
    (liftLane r u p).coeff d =
      if d % M₀ m i = laneShift r u then p.coeff (d / M₀ m i) else 0 := by
  rw [liftLane,coeff_compXpow_mul _ (M₀_pos h)]
  by_cases he : d % M₀ m i = laneShift r u
  · have hs := Nat.mod_add_div d (M₀ m i)
    rw [he] at hs
    have hsub : d - laneShift r u = M₀ m i * (d / M₀ m i) := by omega
    rw [ite_eq_left he, hsub, ite_eq_left ⟨by omega, dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left _ (M₀_pos h)]
  · rw [ite_eq_right he,ite_eq_right]
    rintro ⟨hle,hdiv⟩
    have hmod := mod_sub_of_dvd (M := M₀ m i) (d := d) hdiv (Nat.sub_le _ _)
    rw [Nat.sub_sub_self hle,Nat.mod_eq_of_lt (lane_lt r u)] at hmod
    exact he hmod.symm

lemma liftLane_sum {ι : Type*} (r : Fin (M m i)) (u : Fin (J m i)) (s : Finset ι) (p : ι → ℝ[X]) :
    liftLane r u (∑ t ∈ s, p t) = ∑ t ∈ s, liftLane r u (p t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [liftLane,compXpow]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [liftLane,compXpow,Polynomial.add_comp,mul_add]

lemma liftLane_C_mul (r : Fin (M m i)) (u : Fin (J m i)) (s : ℝ) (p : ℝ[X]) :
    liftLane r u (C s * p) = C s * liftLane r u p := by
  simp only [liftLane,compXpow,Polynomial.mul_comp,C_comp]
  ring

lemma liftLane_full (h : Setup m i) (r : Fin (M m i)) (p : Fin (J m i) → ℝ[X]) (d : ℕ)
    (hd : d % M m i = r.val) :
    ∃ u : Fin (J m i), d = laneShift r u + (d / M₀ m i) * M₀ m i ∧
      (∑ t, liftLane r t (p t)).coeff d = (p u).coeff (d / M₀ m i) := by
  have hu : (d % M₀ m i) / M m i < J m i :=
    Nat.div_lt_of_lt_mul (by
      have he : M m i * J m i = M₀ m i := Nat.mul_comm _ _
      rw [he]
      exact Nat.mod_lt _ (M₀_pos h))
  let u : Fin (J m i) := ⟨_,hu⟩
  have he : d % M₀ m i = laneShift r u := by
    have h₁ := Nat.mod_add_div (d % M₀ m i) (M m i)
    rw [Nat.mod_mod_of_dvd _ (repeats_dvd_M0 m i),hd,Nat.mul_comm (M m i)] at h₁
    exact h₁.symm
  refine ⟨u,?_,?_⟩
  · rw [← he,Nat.mul_comm (d / M₀ m i),Nat.mod_add_div]
  rw [finsetSum_coeff,Finset.sum_eq_single u]
  · rw [liftLane_coeff h,ite_eq_left he]
  · intro t _ hne
    rw [liftLane_coeff h,ite_eq_right]
    intro ht
    have hh := ht.symm.trans he
    unfold laneShift at hh
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right (M_pos h) (Nat.add_left_cancel hh)))
  · simp

variable {a b : ℝ} {l r : Fin (M m i)}

set_option maxHeartbeats 1000000 in
lemma drive_tmpl (h : Setup m i) (cert : TemplateCert i) (hl : theta a b l.val = 0)
    (hr : theta a b r.val = 1) (x : Initial m i) (w : Plans m i) (z : FreePlan m i)
    (j : Fin (J m i)) (idx : ℕ) (hi : idx < cert.spec.N) :
    tangent (tmplReg m i cert.spec a b idx l j) (drive cert.spec l r x w z) =
      ∑ u, liftLane r u (evalG cert.spec (x.a j u) (x.b j u) idx) := by
  let f := fun u => tmplOffDiagVec m i cert.spec l r j u (x.a j u) (x.b j u)
  let v := ∑ u, f u
  have hv : v .eps = 0 := by simp [v,f,Finset.sum_apply,tmplOffDiagVec]
  have h₁ : ∀ k p u t, drive cert.spec l r x w z (.tmpl1 l j k p u t) =
      v (.tmpl1 l j k p u t) := by
    intro k p u t
    by_cases hp : p = r
    · subst p; simp [v,f,Finset.sum_apply,drive,tmplOffDiagVec]
    · simp [v,f,Finset.sum_apply,drive,tmplOffDiagVec,hp]
  have h₂ : ∀ k p u t, drive cert.spec l r x w z (.tmpl2 l j k p u t) =
      v (.tmpl2 l j k p u t) := by
    intro k p u t
    by_cases hp : p = r
    · subst p; simp [v,f,Finset.sum_apply,drive,tmplOffDiagVec]
    · simp [v,f,Finset.sum_apply,drive,tmplOffDiagVec,hp]
  rw [tangent_tmpl_congr h a b _ v rfl hv l j h₁ h₂ idx]
  unfold v
  rw [tangent_sum_dir]
  exact Finset.sum_congr rfl fun u _ => tangent_tmplReg_eq_evalG cert.wf hl hr j u _ _ idx hi

def outputRead (spec : TemplateSpec) (f : ℕ → ℝ) : ℝ[X] :=
  ∑ t ∈ Finset.range spec.N, C (f t) * evalV spec t

lemma drive_read (cert : TemplateCert i) (l : Fin (M m i)) (hr : theta a b r.val = 1)
    (x : Initial m i) (w : Plans m i) (z : FreePlan m i) (c : Fin (S m)) :
    tangent (tmRead m i cert.spec a b c l) (drive cert.spec l r x w z) =
      ∑ u, liftLane r u (outputRead cert.spec (x.f c u)) := by
  unfold tmRead
  rw [tan_sum,Finset.sum_eq_single r]
  · rw [tan_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [tan_sum,outputRead,liftLane_sum,← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [tan_var,liftLane_C_mul,baseVal_tmplReg_eq_evalV cert.wf hr u _ t.isLt]
    simp [drive,liftLane,laneShift,M]
  · intro p _ hp
    rw [tan_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [tan_sum]
    exact Finset.sum_eq_zero fun t _ => tangent_smul_X_eq_zero _ (by simp [drive,hp])
  · simp

def chunkInst (h : Setup m i) (c : Fin (S m)) : Fin (J m i) :=
  ⟨c.val % J m i, Nat.mod_lt _ (J_pos h)⟩

def outInit (h : Setup m i) (spec : TemplateSpec) (x : Initial m i)
    (c : Fin (S m)) (u : Fin (J m i)) : ℝ[X] :=
  (if c.val < spec.u * J m i then
    evalG spec (x.a (chunkInst h c) u) (x.b (chunkInst h c) u)
      (spec.Ns 5 + c.val / J m i)
    else 0) + outputRead spec (x.f c u)

lemma drive_initial (h : Setup m i) (cert : TemplateCert i) (hl : theta a b l.val = 0)
    (hr : theta a b r.val = 1) (x : Initial m i) (w : Plans m i) (z : FreePlan m i)
    (c : Fin (S m)) :
    acc cert.spec a b c l (drive cert.spec l r x w z) 0 =
      ∑ u, liftLane r u (outInit h cert.spec x c u) := by
  have hs : 0 < stop m := (K_pos h).trans_le (Nat.sub_le _ _)
  have ha : ∀ u : Fin (J m i), ∀ p q : ℝ[X],
      liftLane r u (p+q) = liftLane r u p + liftLane r u q := by
    intro u p q; simp only [liftLane,compXpow,Polynomial.add_comp,mul_add]
  rw [acc,readF,dite_eq_left hs,ite_eq_left rfl,drive_read cert l hr,chainReg]
  simp only [outInit,ha,Finset.sum_add_distrib]
  by_cases hc : c.val < cert.spec.u * J m i
  · have hidx := cert.wf.2.2.2.2 (c.val / J m i) (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
    rw [dite_eq_left hc]
    simp only [hc,↓reduceIte]
    exact congrArg (· + ∑ u, liftLane r u (outputRead cert.spec (x.f c u)))
      (drive_tmpl h cert hl hr x w z (chunkInst h c) _ hidx)
  · rw [dite_eq_right hc,tan_zero]
    simp [hc,liftLane,compXpow]

def truncateData (t : ℕ) (f : ℕ → ℝ) : ℝ[X] :=
  ∑ d ∈ Finset.range t, C (f d) * X ^ d

lemma truncateData_coeff (t : ℕ) (f : ℕ → ℝ) (d : ℕ) (hd : d < t) :
    (truncateData t f).coeff d = f d := by
  unfold truncateData
  rw [finsetSum_coeff,Finset.sum_eq_single d]
  · simp
  · intro k _ hk
    rw [coeff_C_mul,coeff_X_pow,ite_eq_right (Ne.symm hk),mul_zero]
  · exact fun hh => False.elim (hh (Finset.mem_range.mpr hd))

lemma outputRead_surj (cert : TemplateCert i) (y : ℕ → ℝ) :
    ∃ f : ℕ → ℝ, ∀ d < cert.spec.N, (outputRead cert.spec f).coeff d = y d := by
  obtain ⟨v,hv⟩ := evalV_span_of_cert cert (fun t => y t.val)
  let f : ℕ → ℝ := fun t => if ht : t < cert.spec.N then v ⟨t,ht⟩ else 0
  refine ⟨f,fun d hd => ?_⟩
  have he : outputRead cert.spec f = ∑ t : Fin cert.spec.N,
      C (v t) * evalV cert.spec t.val := by
    unfold outputRead
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun x _ => by simp [f]
  rw [he]
  exact hv ⟨d,hd⟩

/-- The J determinant is used for a full tuple of outputs at each ordered
pair of instances. Readout data for extra chains use the V determinant. -/
lemma init_data_surj (h : Setup m i) (cert : TemplateCert i)
    (y : Fin (S m) → Fin (J m i) → ℕ → ℝ) :
    ∃ x : Initial m i, ∀ (c : Fin (S m)) (u : Fin (J m i)) (d : ℕ),
      d * M₀ m i < chunkInitLen m i c.val →
        (outInit h cert.spec x c u).coeff d = y c u d := by
  let qy : Fin (J m i) → Fin (J m i) → Fin cert.spec.u → ℕ → ℝ :=
    fun j u t d =>
      if he : t.val * J m i + j.val < S m then y ⟨_,he⟩ u d else 0
  choose lam mu nu hJ using fun (j u : Fin (J m i)) =>
    cert.J_surj (fun t => truncateData (initial i t.val) (qy j u t))
  choose extra hx using fun c u => outputRead_surj cert (y c u)
  let f : Fin (S m) → Fin (J m i) → ℕ → ℝ := fun c u =>
    if c.val < cert.spec.u * J m i then lam (chunkInst h c) u (c.val / J m i) else extra c u
  let x : Initial m i := ⟨mu,nu,f⟩
  refine ⟨x,fun c u d hd => ?_⟩
  unfold chunkInitLen at hd
  rw [← cert.u_eq] at hd
  by_cases hc : c.val < cert.spec.u * J m i
  · rw [ite_eq_left hc] at hd
    let t : Fin cert.spec.u := ⟨c.val / J m i, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    let j := chunkInst h c
    have hdt : d < initial i t.val := Nat.lt_of_mul_lt_mul_right hd
    have hq : (outInit h cert.spec x c u) =
        evalOut cert.spec (lam j u) (mu j u) (nu j u) t.val := by
      simp only [outInit,hc,↓reduceIte,x,f,evalOut,outputRead,j,t]
    have hc' : t.val * J m i + j.val = c.val := by
      dsimp only [t,j,chunkInst]
      rw [Nat.mul_comm,Nat.div_add_mod]
    have hv : qy j u t d = y c u d := by
      have hs : t.val * J m i + j.val < S m := hc' ▸ c.isLt
      unfold qy
      rw [dite_eq_left hs]
      congr 2
    rw [hq,hJ j u t d hdt,truncateData_coeff _ _ _ hdt,hv]
  · rw [ite_eq_right hc] at hd
    have hdt : d < cert.spec.N := by
      rw [cert.N_eq]
      exact Nat.lt_of_mul_lt_mul_right hd
    simpa only [outInit,hc,↓reduceIte,x,f,zero_add] using hx c u d hdt

lemma initial_surj (h : Setup m i) (cert : TemplateCert i) (hl : theta a b l.val = 0)
    (hr : theta a b r.val = 1) (y : Fin (S m) → ℕ → ℝ) :
    ∃ x : Initial m i, ∀ (w : Plans m i) (z : FreePlan m i) (c : Fin (S m)) (d : ℕ),
      d < chunkInitLen m i c.val → d % M m i = r.val →
        (acc cert.spec a b c l (drive cert.spec l r x w z) 0).coeff d = y c d := by
  obtain ⟨x,hx⟩ := init_data_surj h cert (fun c u d => y c (laneShift r u + d * M₀ m i))
  refine ⟨x,fun w z c d hd hm => ?_⟩
  rw [drive_initial h cert hl hr]
  obtain ⟨u,he,hc⟩ := liftLane_full h r (outInit h cert.spec x c) d hm
  rw [hc,hx c u _ ((Nat.div_mul_le_self _ _).trans_lt hd)]
  exact congrArg (y c) he.symm

lemma pair_surj (h : Setup m i) (cert : TemplateCert i) (hl : theta a b l.val = 0)
    (hr : theta a b r.val = 1) (y : Side m → ℕ → ℝ) :
    ∃ v ∈ pairSpace cert.spec l r, ∀ (s : Side m) (d : ℕ),
      d < width m i s → d % M m i = r.val →
      (tangent (raw m i cert.spec a b l s) v).coeff d = y s d := by
  choose w hw hs using fun c => all_blocks h cert hr c (fun t => y (.inl (c,t)))
  choose z hz using fun c : Fin (S m) => source_span h cert hr (stop m) le_rfl (y (.inr c))
  let E := spread m i (K m)
  let residual := fun (c : Fin (S m)) d =>
    y (.inl (c,0)) (d+E) - (piled cert.spec a b r (w c) (K m)).coeff (d+E)
  obtain ⟨x,hx⟩ := initial_surj h cert hl hr residual
  refine ⟨drive cert.spec l r x w z,drive_mem _ _ _ _ _ _,?_⟩
  rintro (⟨c,t⟩|c) d hd hm
  · cases t using Fin.cases with
    | zero =>
      rw [raw, drive_long_piece cert.spec hl,coeff_add,coeff_X_pow_mul']
      change d < chunkPieceW m i c.val 0 at hd
      rw [width_long] at hd
      by_cases he : E ≤ d
      · have hmod := (mod_sub_of_dvd (spread_dvd m i (K m)) he).trans hm
        rw [ite_eq_left he, hx w z c _ (by unfold E at he; omega) hmod]
        dsimp only [residual,E]
        rw [Nat.sub_add_cancel he,sub_add_cancel]
      · rw [ite_eq_right he,zero_add]
        exact hw c d (lt_of_not_ge he) hm
    | succ s =>
      rw [raw,drive_short h cert.spec hl]
      exact hs c s d hd hm
  · rw [raw,drive_free]
    exact hz c d ((n_stop _ _).symm ▸ hd) hm

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
