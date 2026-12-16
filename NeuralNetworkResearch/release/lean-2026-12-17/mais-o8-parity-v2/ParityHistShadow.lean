import ParityHistPath
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

/-- Only the transverse one-step derivative bound is used for comparison
to zero amplitude. Uniformity is in all letters and arbitrary finite n. -/
structure InverseControl (D : Dynamics ι) (C κ : ℝ) : Prop where
  hC : 0 ≤ C
  h0 : 0 ≤ κ
  h1 : κ < 1
  lip : ∀ a u v, u ∈ slab D → v ∈ slab D → dist (D.inv a u) (D.inv a v) ≤
    C * (dist u.1 v.1 + dist u.2.1 v.2.1) + κ*dist u.2.2 v.2.2

def coeff (D : Dynamics ι) (C κ : ℝ) : ℝ := C * (1+D.A*D.R) / (1-κ*D.ρ)

variable {C κ : ℝ}

theorem coeff_id (l : InverseControl D C κ) : C * (1+D.A*D.R) +
    κ * coeff D C κ * D.ρ = coeff D C κ := by
  have h : κ*D.ρ < 1 := (mul_le_of_le_one_right l.h0 D.hρ1.le).trans_lt l.h1
  have hc : coeff D C κ * (1-κ*D.ρ) = _ := div_mul_cancel₀ (C*(1+D.A*D.R))
    (sub_pos.mpr h).ne'
  linarith

theorem zero_end (e : EndData D r s y) : EndData D 0 s y := by
  refine ⟨⟨le_rfl,D.hR.le⟩,e.hy,?_⟩
  have h := mul_nonneg D.hA (sq_nonneg r)
  simp only [zero_pow (show 2 ≠ 0 by decide),mul_zero,sub_zero,add_zero]
  exact (Icc_subset_Icc (sub_le_self _ h) (le_add_of_nonneg_right h)).trans e.hs

theorem path_zero (l : Local D) (e : EndData D 0 s y) (h : path D w 0 s y z)
    (j : Fin (n+1)) : (z j).1 = 0 ∧ (z j).2.1 = s := by
  have hz := path_bounds l e h j
  simpa only [stage,band,bound,zero_mul,zero_pow (show 2 ≠ 0 by decide),mul_zero,
    sub_zero,add_zero,Set.Icc_self, Set.mem_singleton_iff] using
    (And.intro hz.1 hz.2.1)

theorem path_inv (l : Local D) (h : path D w r s y z) (i : Fin n) :
    (z i.castSucc).2.2 = D.inv (w i) ((z i.castSucc).1,(z i.castSucc).2.1,(z i.succ).2.2) := by
  have hx := (h.1 i.succ).2.2
  rw [h.2.2.2 i] at hx ⊢
  exact (l.left _ _ (h.1 i.castSucc) hx).symm

theorem path_inv_slab (h : path D w r s y z) (i : Fin n) :
    ((z i.castSucc).1,(z i.castSucc).2.1,(z i.succ).2.2) ∈ slab D :=
  ⟨(h.1 i.castSucc).1,(h.1 i.castSucc).2.1,(h.1 i.succ).2.2⟩

theorem drift_lip (e : EndData D r s y) {u : Row} {j : ℕ} (hu : u ∈ stage D r s j) :
    dist u.1 0 + dist u.2.1 s ≤ (1+D.A*D.R) * bound D r j := by
  rw [Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hu.1.1]
  have hu' : |u.2.1-s| ≤ band D r j :=
    abs_le.mpr ⟨by linarith [hu.2.1.1],by linarith [hu.2.1.2]⟩
  obtain ⟨h,k,_,_⟩ := bounds D e.hr.1 j
  have t : band D r j ≤ D.A*D.R*bound D r j := by
    unfold band
    rw [sq,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (k.trans e.hr.2) D.hA) h
  rw [add_mul,one_mul]
  exact add_le_add hu.1.2 (hu'.trans t)

theorem transverse_shadow (L : Local D) (c : InverseControl D C κ)
    (e : EndData D r s y) {x : ListOf n} (h : path D w r s y x) (h' : path D w 0 s y z)
    (i : Fin (n+1)) :
    dist (x i).2.2 (z i).2.2 ≤ coeff D C κ * bound D r i.val := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [h.2.2.1,h'.2.2.1,dist_self]
    refine mul_nonneg (div_nonneg (mul_nonneg c.hC
      (add_nonneg zero_le_one (mul_nonneg D.hA D.hR.le))) ?_) (bounds D e.hr.1 _).1
    exact sub_nonneg.mpr ((mul_le_of_le_one_right c.h0 D.hρ1.le).trans c.h1.le)
  | cast i hi =>
    rw [path_inv L h i,path_inv L h' i]
    refine (c.lip (w i) _ _ (path_inv_slab h i) (path_inv_slab h' i)).trans ?_
    simp only [(path_zero L (zero_end e) h' i.castSucc).1,
      (path_zero L (zero_end e) h' i.castSucc).2]
    refine (add_le_add (mul_le_mul_of_nonneg_left (drift_lip e (path_bounds L e h i.castSucc))
      c.hC) (mul_le_mul_of_nonneg_left hi c.h0)).trans (le_of_eq ?_)
    rw [show bound D r i.succ.val = bound D r i.castSucc.val * D.ρ from by
          simp only [bound,Fin.val_succ,pow_succ,←mul_assoc];rfl]
    have hc := congrArg (fun a : ℝ => a * bound D r i.castSucc.val) (coeff_id c)
    dsimp only at hc
    linarith

/-- Exact finite-history conclusion (C.6) including uniqueness for true
forward trajectories in the whole enlarged slab, not just the thin tube. -/
theorem C6 (L : Local D) (hk : 0 ≤ D.k) (c : InverseControl D C κ)
    (e : EndData D r s y) (w : Fin n → ι) :
    ∃ x z : ListOf n, path D w r s y x ∧ path D w 0 s y z ∧
      (∀ u, path D w r s y u → u = x) ∧ (∀ u, path D w 0 s y u → u = z) ∧
      ∀ j : Fin (n+1), (x j).1 ∈ Icc 0 (r * D.ρ^j.val) ∧
        |(x j).2.1 - s| ≤ D.A * (r*D.ρ^j.val)^2 ∧
        dist (x j).2.2 (z j).2.2 ≤ coeff D C κ * (r*D.ρ^j.val) := by
  obtain ⟨x,h,hx⟩ := inverse_exists_unique L hk e w
  obtain ⟨z,h',hz⟩ := inverse_exists_unique L hk (zero_end e) w
  refine ⟨x,z,h,h',hx,hz,fun j => ?_⟩
  have t := path_bounds L e h j
  refine ⟨t.1,?_,transverse_shadow L c e h h' j⟩
  change |(x j).2.1 - s| ≤ band D r j.val
  exact abs_le.mpr ⟨by linarith [t.2.1.1],by linarith [t.2.1.2]⟩

end MAIS.CoinLine.Parity.History

