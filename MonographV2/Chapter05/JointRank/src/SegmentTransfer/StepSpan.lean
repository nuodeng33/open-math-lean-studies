import SegmentTransfer.Source

/-! Two new low blocks and the shifted old interval. Neither the
template nor the post-template register list is assumed spill-free. -/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
open Polynomial Circuit Segment TemplateCore TemplateVerify
noncomputable section

variable {m : ℕ} {i : Fin 8} {spec : TemplateSpec}

abbrev Packet (m : ℕ) (i : Fin 8) := Weights m i × Weights m i

def block (spec : TemplateSpec) (a b : ℝ) (r : Fin (M m i)) (k : ℕ)
    (w : Packet m i) : ℝ[X] :=
  X ^ n m i (k+1) * linearRead spec a b r k w.1 +
    linearRead spec a b r (k+1) w.2

def piled (spec : TemplateSpec) (a b : ℝ) (r : Fin (M m i))
    (w : ℕ → Packet m i) : ℕ → ℝ[X]
  | 0 => 0
  | k+1 => X ^ e m i k * piled spec a b r w k + block spec a b r k (w k)

def spread (m : ℕ) (i : Fin 8) (k : ℕ) := ∑ j ∈ Finset.range k, e m i j

lemma spread_succ (m : ℕ) (i : Fin 8) (k : ℕ) :
    spread m i (k+1) = spread m i k + e m i k := Finset.sum_range_succ _ _

lemma spread_dvd (m : ℕ) (i : Fin 8) (k : ℕ) : M m i ∣ spread m i k :=
  Finset.dvd_sum fun _ _ => repeats_dvd_eAt _ _ _

lemma width_long (m : ℕ) (i : Fin 8) (c : Fin (S m)) :
    chunkPieceW m i c.val 0 = chunkInitLen m i c.val + spread m i (K m) := by
  simp [chunkPieceW,spread,e_step,K]

lemma width_short (m : ℕ) (i : Fin 8) (c : Fin (S m)) (s : Fin (tail m)) :
    chunkPieceW m i c.val s.succ = e m i (K m + s.val) := by
  simp [chunkPieceW,e_step,K]

lemma mod_add_of_dvd {M d k : ℕ} (hk : M ∣ k) : (d+k)%M = d%M := by
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hk,add_zero,Nat.mod_mod]

lemma mod_sub_of_dvd {M d k : ℕ} (hk : M ∣ k) (hd : k ≤ d) : (d-k)%M = d%M := by
  exact (mod_add_of_dvd (d := d-k) hk).symm.trans (congrArg (· % M) (Nat.sub_add_cancel hd))

variable {a b : ℝ} {r : Fin (M m i)}

lemma piled_congr (spec : TemplateSpec) (a b : ℝ) (r : Fin (M m i))
    (w u : ℕ → Packet m i) (k : ℕ) (hw : ∀ j < k, w j = u j) :
    piled spec a b r w k = piled spec a b r u k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [piled,piled,hw k k.lt_succ_self,ih (fun j hj => hw j (by omega))]

lemma block_span (h : Setup m i) (cert : TemplateCert i) (hr : theta a b r.val = 1)
    (k : ℕ) (hk : k < stop m) (y : ℕ → ℝ) :
    ∃ w : Packet m i, ∀ d < e m i k, d % M m i = r.val →
      (block cert.spec a b r k w).coeff d = y d := by
  obtain ⟨f,hf⟩ := source_span h cert hr (k+1) hk y
  let y' := fun d => y (d+n m i (k+1)) -
    (linearRead cert.spec a b r (k+1) f).coeff (d+n m i (k+1))
  obtain ⟨g,hg⟩ := source_span h cert hr k hk.le y'
  refine ⟨(g,f),fun d hd hd' => ?_⟩
  rw [block,coeff_add,coeff_X_pow_mul']
  dsimp only
  by_cases ht : d < n m i (k+1)
  · rw [ite_eq_right (not_le_of_gt ht),zero_add,hf d ht hd']
  · have hn := le_of_not_gt ht
    have hlow : d - n m i (k+1) < n m i k := by rw [e_eq] at hd; omega
    have hm : (d - n m i (k+1)) % M m i = r.val :=
      (mod_sub_of_dvd (repeats_dvd_nAt _ _ _) hn).trans hd'
    rw [ite_eq_left hn,hg _ hlow hm]
    dsimp only [y']
    rw [Nat.sub_add_cancel hn,sub_add_cancel]

lemma piled_span (h : Setup m i) (cert : TemplateCert i) (hr : theta a b r.val = 1)
    (k : ℕ) (hk : k ≤ stop m) (y : ℕ → ℝ) :
    ∃ w : ℕ → Packet m i, ∀ d < spread m i k, d % M m i = r.val →
      (piled cert.spec a b r w k).coeff d = y d := by
  induction k generalizing y with
  | zero => exact ⟨0,fun d hd => by simp [spread] at hd⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := block_span h cert hr k hk y
    let y' := fun d => y (d+e m i k) - (block cert.spec a b r k u).coeff (d+e m i k)
    obtain ⟨w,hw⟩ := ih (by omega) y'
    let z : ℕ → Packet m i := fun j => if j = k then u else w j
    have he : piled cert.spec a b r z k = piled cert.spec a b r w k :=
      piled_congr _ _ _ _ _ _ _ fun j hj => ite_eq_right (ne_of_lt hj)
    have hz : z k = u := ite_eq_left rfl
    refine ⟨z, fun d hd hd' => ?_⟩
    rw [piled,hz,he,coeff_add,coeff_X_pow_mul']
    by_cases ht : d < e m i k
    · rw [ite_eq_right (not_le_of_gt ht),zero_add,hu _ ht hd']
    · have hn := le_of_not_gt ht
      have hl : d - e m i k < spread m i k := by rw [spread_succ] at hd; omega
      have hm : (d - e m i k) % M m i = r.val :=
        (mod_sub_of_dvd (repeats_dvd_eAt _ _ _) hn).trans hd'
      rw [ite_eq_left hn,hw _ hl hm]
      dsimp only [y']
      rw [Nat.sub_add_cancel hn,sub_add_cancel]

lemma all_blocks (h : Setup m i) (cert : TemplateCert i) (hr : theta a b r.val = 1)
    (c : Fin (S m)) (y : Fin (tail m + 1) → ℕ → ℝ) :
    ∃ w : ℕ → Packet m i,
      (∀ d < spread m i (K m), d % M m i = r.val →
        (piled cert.spec a b r w (K m)).coeff d = y 0 d) ∧
      ∀ s : Fin (tail m), ∀ d < chunkPieceW m i c.val s.succ, d % M m i = r.val →
        (block cert.spec a b r (K m + s.val) (w (K m+s.val))).coeff d = y s.succ d := by
  obtain ⟨p,hp⟩ := piled_span h cert hr (K m) (Nat.sub_le _ _) (y 0)
  choose u hu using fun s : Fin (tail m) =>
    block_span h cert hr (K m+s.val) (by rw [← K_stop h]; omega) (y s.succ)
  let w : ℕ → Packet m i := fun k =>
    if hk : K m ≤ k ∧ k < stop m then
      u ⟨k-K m,by have := K_stop h; omega⟩
    else p k
  have hw : piled cert.spec a b r w (K m) = piled cert.spec a b r p (K m) :=
    piled_congr _ _ _ _ _ _ _ (fun j hj => dite_eq_right (fun ht => (not_le_of_gt hj) ht.1))
  refine ⟨w, hw.symm ▸ hp, fun s d hd hmod => ?_⟩
  have hh : K m ≤ K m + s.val ∧ K m + s.val < stop m := by rw [← K_stop h]; omega
  have hw' : w (K m+s.val) = u s := by
    unfold w
    rw [dite_eq_left hh]
    congr 1; exact Fin.ext (by simp)
  rw [hw']
  rw [width_short] at hd
  exact hu s d hd hmod

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer.RankLift
