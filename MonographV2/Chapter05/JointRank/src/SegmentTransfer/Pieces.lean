import SegmentTransfer.JointRankFull
import SegmentTransfer.IntervalRank

/-!
Separate polynomials *before* the final shifts. The layer number here starts
at zero on the first post-template layer. Free F-parameters are attached to
the preceding piece. G-parameters are attached to their own layer.
-/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
open Polynomial Circuit Segment TemplateCore TemplateVerify
noncomputable section

variable {m : ℕ} {i : Fin 8} {spec : TemplateSpec}

abbrev K (m : ℕ) := depth m - 6 - tail m
abbrev stop (m : ℕ) := depth m - 6
abbrev M (m : ℕ) (i : Fin 8) := repeats m i
abbrev n (m : ℕ) (i : Fin 8) (k : ℕ) := nAt m i (7 + k)
abbrev e (m : ℕ) (i : Fin 8) (k : ℕ) := eAt m i (7 + k)
abbrev Side (m : ℕ) := (Fin (S m) × Fin (tail m + 1)) ⊕ Fin (S m)
abbrev Owner (m : ℕ) (i : Fin 8) := Fin (M m i) × Side m
abbrev Ctrl (m : ℕ) (i : Fin 8) (spec : TemplateSpec) := Point (ParamIdx m i spec)
abbrev RegPoly (m : ℕ) (i : Fin 8) (spec : TemplateSpec) := (Param (ParamIdx m i spec))[X]

lemma K_pos (h : Setup m i) : 0 < K m := by
  have := h.room.depth_lower
  unfold K; omega

lemma K_stop (h : Setup m i) : K m + tail m = stop m := by
  have := h.room.depth_lower
  unfold K stop; omega

lemma M₀_pos (h : Setup m i) : 0 < M₀ m i := h.room.starting.2.1
lemma M_pos (h : Setup m i) : 0 < M m i := Nat.pos_of_mul_pos_left (M₀_pos h)
lemma J_pos (h : Setup m i) : 0 < J m i := Nat.pos_of_mul_pos_right (M₀_pos h)
lemma N_pos (i : Fin 8) : 0 < N i := by fin_cases i <;> decide
lemma n7_pos (h : Setup m i) : 0 < n₇ m i := Nat.mul_pos (N_pos i) (M₀_pos h)
lemma U_pos (h : Setup m i) : 0 < U m i := lt_of_lt_of_le (n7_pos h) (Nat.le_add_right _ _)
lemma S_pos (m : ℕ) : 0 < S m := by
  unfold S; exact Nat.mul_pos (by decide) (pow_pos (q_pos m) _)

lemma n_eq (m : ℕ) (i : Fin 8) (k : ℕ) : n m i k = n₇ m i + k * A m i :=
  jrf_nAt_eq m i k

lemma n_stop (m : ℕ) (i : Fin 8) : n m i (stop m) = U m i := n_eq _ _ _

lemma n_mono {a b : ℕ} (hab : a ≤ b) : n m i a ≤ n m i b := by
  rw [n_eq, n_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hab) _

lemma e_eq (m : ℕ) (i : Fin 8) (k : ℕ) : e m i k = n m i (k+1) + n m i k := by
  unfold e n
  rw [eAt_eq m i (by omega)]
  rfl

lemma e_step (m : ℕ) (i : Fin 8) (k : ℕ) :
    e m i k = stepWidth (n₇ m i) (A m i) k := by
  simp [e, eAt]

def width (m : ℕ) (i : Fin 8) : Side m → ℕ
  | .inl (c,s) => chunkPieceW m i c.val s
  | .inr _ => U m i

def startPos (m : ℕ) (i : Fin 8) : Owner m i → ℕ
  | (l, .inl (c,s)) => zStart m i c s l.val
  | (l, .inr c) => l.val * (S m * U m i) + c.val * U m i

abbrev ownerWidth (m : ℕ) (i : Fin 8) (a : Owner m i) := width m i a.2

lemma width_dvd (m : ℕ) (i : Fin 8) (a : Side m) : M m i ∣ width m i a := by
  rcases a with ⟨c,s⟩|c
  · exact repeats_dvd_chunkPieceW _ _ _ _
  · exact repeats_dvd_U _ _

lemma width_pos (h : Setup m i) (a : Side m) : 0 < width m i a := by
  rcases a with ⟨c,s⟩|c
  · change 0 < chunkPieceW m i _ _
    unfold chunkPieceW
    have hp := n7_pos h
    split_ifs
    · unfold chunkInitLen
      split_ifs with hc
      · have hj : c.val / J m i < u i := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hi := (template_count i).2.2 ⟨_,hj⟩
        exact lt_of_lt_of_le (Nat.mul_pos ((N_pos i).trans_le hi.1) (M₀_pos h))
          (Nat.le_add_right _ _)
      · omega
    · unfold stepWidth; omega
  · exact U_pos h

lemma width_le_W (h : Setup m i) (c : Fin (S m)) (s : Fin (tail m + 1)) :
    chunkPieceW m i c.val s ≤ W m i := by
  refine le_trans ?_ (chunkTotal_le_W m i h.room c.val)
  exact Finset.single_le_sum (f := chunkPieceW m i c.val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)

def tmRead (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (a b : ℝ)
    (c : Fin (S m)) (l : Fin (M m i)) : RegPoly m i spec :=
  ∑ l' : Fin (M m i), ∑ u' : Fin (J m i), ∑ t : Fin spec.N,
    (MvPolynomial.X (ParamIdx.tmplRead c l l' u' t) : Param (ParamIdx m i spec)) •
      tmplReg m i spec a b t.val l' u'

def readF (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (a b : ℝ)
    (k : ℕ) (c : Fin (S m)) (l : Fin (M m i)) : RegPoly m i spec :=
  if hk : k < stop m then
    if k = 0 then tmRead m i spec a b c l
    else
      ∑ r : Fin (U m i),
        if r.val < n m i k then
          (MvPolynomial.X (ParamIdx.layerF ⟨k,hk⟩ c l r) : Param (ParamIdx m i spec)) •
            allReg m i spec a b r.val
        else 0
  else
    ∑ r : Fin (U m i),
      (MvPolynomial.X (ParamIdx.finalRead c l r) : Param (ParamIdx m i spec)) •
        allReg m i spec a b r.val

def readG (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (a b : ℝ)
    (k : ℕ) (c : Fin (S m)) (l : Fin (M m i)) : RegPoly m i spec :=
  if hk : k < stop m then
    ∑ r : Fin (U m i),
      if r.val < n m i k then
        (MvPolynomial.X (ParamIdx.layerG ⟨k,hk⟩ c l r) : Param (ParamIdx m i spec)) •
          allReg m i spec a b r.val
      else 0
  else 0

def headPart (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (a b : ℝ)
    (c : Fin (S m)) (s : Fin (tail m + 1)) (l : Fin (M m i)) : RegPoly m i spec :=
  if s.val = 0 then chainReg m i spec a b (K m) c l
  else
    let k := K m + (s.val - 1)
    liftP (layerD m i a b k c l.val) * readG m i spec a b k c l

def piece (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (a b : ℝ)
    (c : Fin (S m)) (s : Fin (tail m + 1)) (l : Fin (M m i)) : RegPoly m i spec :=
  headPart m i spec a b c s l +
  readF m i spec a b (K m + s.val) c l + diagPiecePoly m i spec c s l

def raw (m : ℕ) (i : Fin 8) (spec : TemplateSpec) (a b : ℝ) (l : Fin (M m i)) :
    Side m → RegPoly m i spec
  | .inl (c,s) => piece m i spec a b c s l
  | .inr c => freeSide m i spec a b c l

lemma long_step {a b : ℝ} {k : ℕ} (hk : k < K m)
    (c : Fin (S m)) (l : Fin (M m i)) {v : Ctrl m i spec} (hv : v .eps = 0) :
    tangent (chainReg m i spec a b (k+1) c l) v =
      layerA m i a b k c l.val *
        (C (1 - theta a b l.val) * tangent (chainReg m i spec a b k c l) v +
          tangent (readF m i spec a b k c l) v) +
      layerD m i a b k c l.val * tangent (readG m i spec a b k c l) v := by
  have hs : k < stop m := lt_of_lt_of_le hk (Nat.sub_le _ _)
  rw [tangent_chainReg_succ_long hs hk c l hv, readF, dite_eq_left hs,
    readG, dite_eq_left hs, layerA, ite_eq_left hk, layerD, ite_eq_left hk]
  rfl

set_option maxHeartbeats 900000 in
lemma short_step {a b : ℝ} (h : Setup m i) (c : Fin (S m)) (l : Fin (M m i))
    (t : Fin (tail m)) {v : Ctrl m i spec} (hv : v .eps = 0) :
    tangent (chainReg m i spec a b (K m + t.val + 1) c l) v =
      X ^ jumpGamma m i c t *
        (tangent (chainReg m i spec a b (K m + t.val) c l) v +
          tangent (readF m i spec a b (K m + t.val) c l +
            diagPiecePoly m i spec c t.castSucc l) v) +
      tangent (headPart m i spec a b c t.succ l) v := by
  have hs : K m + t.val < stop m := by rw [← K_stop h]; omega
  have ht : K m ≤ K m + t.val := Nat.le_add_right _ _
  have he : (⟨K m + t.val - K m, by omega⟩ : Fin (tail m)) = t := Fin.ext (by simp)
  have h₀ := tangent_chainReg_succ_short (α := a) (β := b) hs ht c l hv
  dsimp only at h₀
  rw [he] at h₀
  unfold headPart
  simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [tangent_mul, baseVal_map_C, tangent_map_C, mul_zero, add_zero,
    readF, dite_eq_left hs, readG, dite_eq_left hs, layerD, ite_eq_right (not_lt_of_ge ht)]
  exact h₀

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
