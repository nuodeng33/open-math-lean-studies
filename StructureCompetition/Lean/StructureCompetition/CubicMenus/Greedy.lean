module

public import StructureCompetition.CubicMenus.Strict

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

variable {x : Fin n → ℝ} {w : ℝ} {p q : ℕ}

variable {T : Finset (Fin (n+1))} {j : ℕ}

/-- Monotonicity in the number of entries protected from clipping. -/
lemma signCost_mono (hb : 0 ≤ b) (hw : 0 < w) (t : ℝ) {u : ℕ} (hu : 0 < u) :
    Monotone fun p => signCost b t w p u := by
  intro p q h
  unfold signCost
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right h u))
    (Real.rpow_nonneg (hb.trans (level_gt hw hu).le) _)

lemma endViolation_mono (hb : 0 ≤ b) (hw : 0 < w) {m : ℕ}
    (h : p ≤ q) (hv : EndViolation m b t w q) : EndViolation m b t w p := by
  obtain ⟨u,hu,hs,hc⟩ := hv
  exact ⟨u,hu,by omega,(signCost_mono hb hw t hu h).trans_lt hc⟩

lemma gapViolation_mono (hb : 0 ≤ b) (hw : 0 < w) {l r : ℕ}
    (hl : l ≤ p) (hr : q ≤ r) (h : GapViolation n b t w p q) :
    GapViolation n b t w l r := by
  obtain ⟨u,v,hu,hv,hs,hc⟩ := h
  exact ⟨u,v,hu,hv,by omega,(add_le_add (signCost_mono hb hw t hu hl)
    (signCost_mono hb hw t hv (Nat.sub_le_sub_left hr n))).trans_lt hc⟩

lemma no_gap_one_step (b t w : ℝ) {p q : ℕ} (h : q ≤ p+1) :
    ¬GapViolation n b t w p q := by
  rintro ⟨_,_,_,_,hs,_⟩
  omega

lemma end_at_n (b t w : ℝ) (n : ℕ) : ¬EndViolation n b t w n := by
  rintro ⟨u,hu,hs,_⟩
  omega

/-- Greatest count satisfying a nonempty scalar test. -/
noncomputable def farthest (P : Fin (n+1) → Prop) (h : P 0) : Fin (n+1) := by
  classical
  exact (Finset.univ.filter P).max' ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

lemma farthest_ok (P : Fin (n+1) → Prop) (h : P 0) : P (farthest P h) := by
  classical
  exact (Finset.mem_filter.mp (Finset.max'_mem _ _)).2

lemma le_farthest {P : Fin (n+1) → Prop} (h : P 0) {i : Fin (n+1)} (hi : P i) :
    i ≤ farthest P h := by
  classical
  exact Finset.le_max' (Finset.univ.filter P) _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)

noncomputable def startCut (n : ℕ) (b t w : ℝ) : Fin (n+1) :=
  farthest (fun q => ¬EndViolation n b t w (n-q.val)) (end_at_n b t w n)

noncomputable def jump (b t w : ℝ) (p : Fin (n+1)) : Fin (n+1) :=
  farthest (fun q => ¬GapViolation n b t w p.val q.val) (no_gap_one_step b t w (Nat.zero_le _))

lemma startCut_ok (n : ℕ) (b t w : ℝ) :
    ¬EndViolation n b t w (n-(startCut n b t w).val) :=
  farthest_ok (fun q : Fin (n+1) => ¬EndViolation n b t w (n-q.val)) _

lemma le_startCut {p : Fin (n+1)} (h : ¬EndViolation n b t w (n-p.val)) :
    p ≤ startCut n b t w :=
  le_farthest (P := fun q : Fin (n+1) => ¬EndViolation n b t w (n-q.val)) _ h

lemma end_ok_iff_start (hb : 0 ≤ b) (hw : 0 < w) (p : Fin (n+1)) :
    ¬EndViolation n b t w p.val ↔ n-(startCut n b t w).val ≤ p.val := by
  constructor
  · intro h
    have h' : ¬EndViolation n b t w (n-(n-p.val)) := by rwa [show n-(n-p.val) = p.val by omega]
    have hh := le_startCut (p := ⟨n-p.val,by omega⟩) h'
    change n-p.val ≤ (startCut n b t w).val at hh
    omega
  · intro h h'
    exact startCut_ok n b t w (endViolation_mono hb hw h h')

lemma jump_ok (b t w : ℝ) (p : Fin (n+1)) :
    ¬GapViolation n b t w p.val (jump b t w p).val :=
  farthest_ok (fun q : Fin (n+1) => ¬GapViolation n b t w p.val q.val) _

lemma le_jump {p q : Fin (n+1)} (h : ¬GapViolation n b t w p.val q.val) :
    q ≤ jump b t w p :=
  le_farthest (P := fun i : Fin (n+1) => ¬GapViolation n b t w p.val i.val) _ h

lemma jump_ge (b t w : ℝ) (p : Fin (n+1)) : p ≤ jump b t w p :=
  le_jump (no_gap_one_step b t w (Nat.le_succ _))

lemma jump_progress (b t w : ℝ) {p : Fin (n+1)} (hp : p.val < n) : p < jump b t w p := by
  let q : Fin (n+1) := ⟨p.val+1,by omega⟩
  have hq : q ≤ jump b t w p := le_jump (no_gap_one_step b t w le_rfl)
  exact lt_of_lt_of_le (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)) hq

lemma jump_mono (hb : 0 ≤ b) (hw : 0 < w) :
    Monotone (jump (n := n) b t w) := by
  intro p q h
  apply le_jump
  exact fun h' => jump_ok b t w p (gapViolation_mono hb hw (Fin.mk_le_mk.mp h) le_rfl h')

/-- Zero-based, with the absorbing state n after the last possible step. -/
noncomputable def greedyCut (n : ℕ) (b t w : ℝ) : ℕ → Fin (n+1)
  | 0 => startCut n b t w
  | k+1 => jump b t w (greedyCut n b t w k)

lemma greedy_mono (n : ℕ) (b t w : ℝ) : Monotone (greedyCut n b t w) :=
  monotone_nat_of_le_succ fun k => by rw [greedyCut]; apply jump_ge

noncomputable def chosen (n : ℕ) (b t w : ℝ) (k : ℕ) : Finset (Fin (n+1)) :=
  (Finset.range k).image (greedyCut n b t w)

lemma chosen_card_le (n k : ℕ) (b t w : ℝ) : (chosen n b t w k).card ≤ k :=
  Finset.card_image_le.trans (Finset.card_range k).le

end StructureCompetition.CubicMenus
