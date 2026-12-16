import ParityUniformPair

/-! A single Lyapunov allowance absorbs the entire longitudinal drift.
    No uniform-in-time error term or limiting orbit is assumed. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed Plane Filter
open scoped Topology

variable {α δ σ : ℝ} {r : Phase} {m : Choice}

def room (δ : ℝ) (r : Phase) :=
  |r.1| < δ ∧ 0 < r.2.1 ∧ (1-roof)*|r.2.2.1-C0|+r.2.1 < (1-roof)*δ

theorem credit (h : room δ r) : |r.2.1| < δ ∧ |r.2.2.1-C0| < δ := by
  have hh := constants0
  have hu := sub_pos.mpr hh.2.2.2.2.1
  have hv := hh.2.2.1.trans hh.2.2.2.1
  have hx := mul_nonneg hu.le (abs_nonneg (r.2.2.1-C0))
  have ha := (abs_nonneg _).trans_lt h.1
  constructor
  · rw [abs_of_pos h.2.1]
    linarith only [h.2.2,hx,mul_pos ha hv]
  · apply lt_of_mul_lt_mul_left _ hu.le
    linarith only [h.2.2,h.2.1]

theorem room_step (h : room δ r) (hδ : δ < 1) (hσ : |σ| = 1) (hs : Safe m σ r) :
    room δ (move m σ r) := by
  obtain ⟨_,_,_,_,_,hl,hq,hr⟩ := hs
  have hd := h.2.1
  have hk := sub_pos.mpr constants0.2.2.2.2.1
  have hy : |r.1 * r.2.1 * σ * longitudinal (vfield m σ r)| ≤ r.2.1 := by
    rw [abs_mul,abs_mul,abs_mul,hσ,mul_one,abs_of_pos hd]
    calc
      _ ≤ 1*r.2.1*1 := mul_le_mul
        (mul_le_mul_of_nonneg_right (h.1.trans hδ).le hd.le) hl.le (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hm := (abs_add_le (r.2.2.1-C0) (r.1 * r.2.1 * σ * longitudinal (vfield m σ r))).trans
    (add_le_add (le_refl _) hy)
  rw [sub_add_eq_add_sub] at hm
  refine ⟨h.1,mul_pos hd hq,?_⟩
  change (1-roof)*|r.2.2.1+r.1*r.2.1*σ*longitudinal (vfield m σ r)-C0|
    + r.2.1*factor m σ r < _
  linarith only [h.2.2,mul_le_mul_of_nonneg_left hm hk.le,mul_lt_mul_of_pos_left hr hd]

def Ready (α δ : ℝ) (S : State) :=
  ∃ r : Phase, ∃ b : Bool, S = lift α 1 r ∧ r.1 = α^4 ∧ room δ r ∧ r.2.2.2 ∈ polygon b

theorem two_step (hα : 0 < α) (hδ : δ < 1) (hu : ∀ k, extendsAt δ k)
    {S : State} (h : Ready α δ S) :
    0 < f S (probe L) ∧ ¬ 0 < f (update L eps (α^2) S) (probe L) ∧
    Ready α δ (update L eps (α^2) (update L eps (α^2) S)) := by
  obtain ⟨r,b,rfl,hb,hr,hw⟩ := h
  obtain ⟨j,hj,hm⟩ := matching hw
  obtain ⟨h0,h1,hv,h2⟩ := hu (b,j) r hj hr.1 (credit hr).1 (credit hr).2
  let m := headMask j.val
  let z := move m 1 r
  have hb' : z.1 = α^4 := hb
  have hr' : room δ z := room_step hr hδ (abs_one) h0
  have hr'' := room_step hr' hδ (abs_neg (1:ℝ) |>.trans abs_one) h1
  have hst := chart_update hα (show (1:ℝ)^2 = 1 by norm_num) hb h0.1
    (actual_mask hα hb hr.2.1 h0 hm) h0.2.2.2.2.2.2.1
  have hst' := chart_update hα (show (-1:ℝ)^2 = 1 by norm_num) hb' h1.1
    (actual_mask hα hb' hr'.2.1 h1 (matching_middle hv)) h1.2.2.2.2.2.2.1
  rw [hst,hst',neg_neg]
  refine ⟨(output_positive hα hb hr.2.1 h0).mpr zero_lt_one,
    mt (output_positive hα hb' hr'.2.1 h1).mp (by norm_num),
    _,!b,rfl,hb',hr'',?_⟩
  exact fun a ha => (h2 a ha).le

theorem all_steps (hα : 0 < α) (hδ : δ < 1) (hu : ∀ k, extendsAt δ k)
    {S : State} (h : Ready α δ S) (n : ℕ) :
    S ∈ hit (α^2) (2*n) ∧ S ∉ hit (α^2) (2*n+1) := by
  have hx (k : ℕ) : Ready α δ (Z (α^2) (2*k) S) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      rw [show 2*(k+1) = 2*k+1+1 by omega,zstep,zstep]
      exact (two_step hα hδ hu ih).2.2
  exact ⟨(two_step hα hδ hu (hx n)).1,(two_step hα hδ hu (hx n)).2.1⟩

theorem patch_plus (hα : 0 < α) (hδ : δ < 1) (hu : ∀ k, extendsAt δ k)
    {S : State} (h : Ready α δ S) : S ∈ plus (α^2) := by
  refine ⟨Eventually.of_forall (fun n => (all_steps hα hδ hu h n).1),?_⟩
  intro hh
  obtain ⟨n,hn⟩ := (show ∀ᶠ n : ℕ in atTop, S ∈ hit (α^2) (2*n+1) from hh).exists
  exact (all_steps hα hδ hu h n).2 hn

end MAIS.CoinLine.Parity.Original
