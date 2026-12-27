module

public import LogRank.Splice
public import LogRank.RealMenuFree

/-!
The dimension budget can be relaxed from half to three quarters
to round at inverse-polynomial entrywise error in place of factorial error.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {r n q : ℕ} {X Y : Type}

def cubicRadius (r : ℕ) : ℝ := 1 / (4 * ((r : ℝ) + 1) + 1)^3

theorem cubicRadius_pos (r : ℕ) : 0 < cubicRadius r := by
  unfold cubicRadius
  positivity

theorem cubicRadius_le (r : ℕ) : cubicRadius r ≤ 1 := by
  unfold cubicRadius
  exact div_le_self zero_le_one (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]))

private theorem cubic_budget (hn : 0 < n) (hnr : n ≤ r+1) (hq : n ≤ 3*(n-q)) :
    (4*(n:ℝ))^n * cubicRadius r ^ (n-q) < 1 := by
  let a : ℝ := 4 * ((r : ℝ) + 1) + 1
  have ha : 1 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hp : (0:ℝ) < a := zero_lt_one.trans_le ha
  have hx : 4 * (n:ℝ) < a := by
    have : (n:ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast hnr
    unfold a
    linarith
  have h : (4*(n:ℝ))^n < a ^ (3*(n-q)) :=
    (pow_lt_pow_left₀ hx (by positivity) hn.ne').trans_le (pow_le_pow_right₀ ha hq)
  change _ * (1 / a^3)^(n-q) < 1
  rw [one_div,inv_pow,← pow_mul,← div_eq_mul_inv,div_lt_one (by positivity)]
  exact h

theorem rank_gap {M B : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n) (hnr : n ≤ r+1)
    (hq : n ≤ 3*(n-q)) (hm : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hb : B.rank ≤ q) (h : ∀ i j, |M i j - B i j| ≤ cubicRadius r) :
    M.det = 0 := by
  by_contra hd
  have h2 (i j) : |B i j| ≤ 2 := by
    have hr := (abs_le.mp (h i j))
    have hε := cubicRadius_le r
    apply abs_le.mpr
    rcases hm i j with hi | hi <;> constructor <;> linarith
  have h' : ∀ i j, |(M-B) i j| ≤ cubicRadius r := h
  have he := determinant_error_bound h' h2 (cubicRadius_pos r).le (cubicRadius_le r) hb
  rw [add_sub_cancel] at he
  exact (RealMenu.boolean_det_ge_one M hm hd).not_gt (he.trans_lt (cubic_budget hn hnr hq))

variable [Fintype Y]

theorem rank_round_of_det {t : ℝ} {q s : ℕ} {f : X → Y → Bool} {S : Finset X}
    (hd : ∀ (M B : Matrix (Fin (s+1)) (Fin (s+1)) ℝ),
      (∀ i j, M i j = 0 ∨ M i j = 1) → B.rank ≤ q →
      (∀ i j, |M i j - B i j| ≤ t) → M.det = 0)
    (L : Submodule ℝ (Y → ℝ)) (hL : Module.finrank ℝ L ≤ q)
    (h : ∀ x ∈ S, ∃ z ∈ L, dist ((bitMatrix f).row x) z < t) :
    Thin f s S := by
  let n := s+1
  let M := bitMatrix (strip f S)
  change M.rank ≤ s
  by_contra! hn
  have hk : n ≤ M.transpose.rank := by rw [Matrix.rank_transpose]; exact hn
  obtain ⟨c,hc,_⟩ := code_columns M.transpose
  let e := Fin.castLEEmb hk
  let g (i : Fin n) := f (c (e i)).val
  have hi : LinearIndependent ℝ (bitMatrix g).row := hc.comp e e.injective
  obtain ⟨j, hj⟩ := RealMenu.coordinates _ hi
  choose z hz he using fun i : Fin n => h (c (e i)).val (c (e i)).property
  let Z := Matrix.of z
  have hsub : Submodule.span ℝ (Set.range Z.row) ≤ L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact hz i
  have hZ : Z.rank ≤ q := by
    rw [← Matrix.finrank_span_range_row]
    exact (Submodule.finrank_mono hsub).trans hL
  have hB := (Z.rank_submatrix_le id j).trans hZ
  apply hj
  apply hd _ _ (fun i m => RealMenu.binary g i (j m)) hB
  intro i m
  exact (Real.dist_eq _ _ ▸ dist_le_pi_dist ((bitMatrix g).row i) (z i) (j m)).trans (he i).le

theorem rank_round {f : X → Y → Bool} {S : Finset X}
    (L : Submodule ℝ (Y → ℝ)) (hL : Module.finrank ℝ L ≤ (r+1)/2)
    (h : ∀ x ∈ S, ∃ z ∈ L, dist ((bitMatrix f).row x) z < cubicRadius r) :
    Thin f ((3*r+1)/4) S := by
  apply rank_round_of_det _ L hL h
  intro M B hm hb he
  exact rank_gap (by omega) (by omega) (by omega) hm hb he

theorem relaxed_library [Fintype X] (f : X → Y → Bool) {k : ℕ} (hk : 0 < k)
    (h : freeMenuError f ((r+1)/2) k < cubicRadius r) :
    Library (Thin f ((3*r+1)/4)) Finset.univ k :=
  library_of_freeMenu_lt hk h (fun L hL _ => rank_round L hL)

theorem relaxed_stripLibrary [Fintype X] (f : X → Y → Bool) {k : ℕ} (hk : 0 < k)
    (h : freeMenuMin f ((r+1)/2) k < cubicRadius r) :
    StripLibrary f ((3*r+1)/4) k :=
  (min_lt_iff.mp h).imp (relaxed_library f hk) (relaxed_library (Function.swap f) hk)

end LogRank
