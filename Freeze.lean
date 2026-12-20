module

public import BasinInvariant
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Choose

@[expose] public section

/-! Explicit and eventual freezing on the mixed-label basin F. -/
noncomputable section
namespace MAIS.CoinLine.Mixed
open MAIS.O8PureMask
variable {L m : ℕ} {ε η s d : ℝ} {S : Net m} {j : Fin m} {P : Shape L}

def evolve (L : ℕ) (ε η : ℝ) (S : Net m) : ℕ → Net m :=
  Nat.rec S (fun _ X => update L ε η X)

theorem Safe.all (h : Safe L S) (hv : Valid L ε η) (n : ℕ) :
    Safe L (evolve L ε η S n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.next hv

theorem off_all (h : off L (S j).2) (n : ℕ) :
    evolve L ε η S n j = S j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : off L (evolve L ε η S n j).2 := ih.symm ▸ h
    exact (off_fixed (η := η) (ε := ε) hn).trans ih

theorem Tracks.all (h : Tracks P (S j)) (hv : Valid L ε η) (n : ℕ) :
    Tracks P (evolve L ε η S n j) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.propagates hv

theorem Tracks.dead_by (h : Tracks P (S j)) (hv : Valid L ε η)
    (hb : Basin L S) {K : ℕ}
    (budget : ∀ i : Datum L, g (S j).2 i ≤
      K * (η * P.δ * (weight ε i / 2 * ip (x i) (x i)))) :
    off L (evolve L ε η S K j).2 := by
  intro i
  apply nonpos_at_of_uniform_drop
    (z := fun n => g (evolve L ε η S n j).2 i) _ _ (budget i)
  · exact fun n => (h.all hv n).gate_noninc hv (w := x i)
      (fun k => (x_ip_pos _ _).le)
  · exact fun n => (h.all hv n).drop hv (hb.safe.all hv n) i

def norm₁ (u : Hidden) : ℝ := |u.1| + |u.2.1| + |u.2.2|
def norm₂ (u : Hidden) : ℝ := Real.sqrt (u.1^2 + u.2.1^2 + u.2.2^2)

theorem norm₁_nn (u : Hidden) : 0 ≤ norm₁ u := by unfold norm₁; positivity

/-- Each input coordinate is bounded by half the squared input norm (c≥1).
This sharper ℓ¹ budget avoids conditioning on a random direction. -/
theorem l1_budget (u : Hidden) (i : Datum L) :
    g u i ≤ norm₁ u * ip (x i) (x i) / 2 := by
  have hc : (1 : ℝ) ≤ (c i : ℝ) := by exact_mod_cast (encoded i).2.1
  have h₀ : 2 ≤ ip (x i) (x i) := by
    simp only [ip, x]
    nlinarith only [hc, sq_nonneg (p i : ℝ)]
  have hp : 2 * (p i : ℝ) ≤ ip (x i) (x i) := by
    simp only [ip, x]
    nlinarith only [sq_nonneg ((p i : ℝ) - 1), sq_nonneg (c i : ℝ)]
  have hc' : 2 * (c i : ℝ) ≤ ip (x i) (x i) := by
    simp only [ip, x]
    nlinarith only [sq_nonneg ((c i : ℝ) - 1), sq_nonneg (p i : ℝ)]
  change u.1 + u.2.1 * (p i : ℝ) + u.2.2 * (c i : ℝ) ≤ _
  unfold norm₁
  linarith only [le_abs_self u.1, mul_le_mul_of_nonneg_left h₀ (abs_nonneg u.1),
    mul_le_mul_of_nonneg_right (le_abs_self u.2.1) (Nat.cast_nonneg (α := ℝ) (p i)),
    mul_le_mul_of_nonneg_right (le_abs_self u.2.2) (Nat.cast_nonneg (α := ℝ) (c i)),
    mul_le_mul_of_nonneg_left hp (abs_nonneg u.2.1),
    mul_le_mul_of_nonneg_left hc' (abs_nonneg u.2.2)]

theorem l2_budget (u : Hidden) (i : Datum L) :
    g u i ≤ norm₂ u * ip (x i) (x i) := by
  have hn : 0 ≤ norm₂ u := Real.sqrt_nonneg _
  have hn' : norm₂ u ^ 2 = u.1^2 + u.2.1^2 + u.2.2^2 :=
    Real.sq_sqrt (by positivity)
  have hcs : g u i ^ 2 ≤ norm₂ u ^ 2 * ip (x i) (x i) := by
    rw [hn']
    simp only [g, gate, ip]
    linarith only [sq_nonneg (u.1 * (x i).1 - u.2.1),
      sq_nonneg (u.1 * (x i).2 - u.2.2),
      sq_nonneg (u.2.1 * (x i).2 - u.2.2 * (x i).1)]
  have hq : g u i ^ 2 ≤ (norm₂ u * ip (x i) (x i)) ^ 2 := by
    rw [mul_pow]
    exact hcs.trans (mul_le_mul_of_nonneg_left
      (by nlinarith only [x_ip i i]) (sq_nonneg _))
  exact le_of_sq_le_sq hq (mul_nonneg hn (x_ip_pos _ _).le)

theorem Valid.min_pos (hv : Valid L ε η) : 0 < minWeight L ε :=
  div_pos hv.eps (pow_pos (by exact_mod_cast hv.length) _)

theorem Pure.dead_budget (h : Pure L (S j) s d) (hv : Valid L ε η)
    (hb : Basin L S) {K : ℕ} (hK : 0 < K) {R : ℝ}
    (hR : ∀ i : Datum L, g (S j).2 i ≤ R * ip (x i) (x i) / 2)
    (hδ : R / (η * minWeight L ε * K) ≤ -s * (S j).1 - d) :
    off L (evolve L ε η S K j).2 := by
  obtain ⟨P, he, ht⟩ := h.to_tracks
  apply ht.dead_by hv hb
  intro i
  rw [← he] at hδ
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  have hw := (div_le_iff₀ (mul_pos (mul_pos hv.pos hv.min_pos) hk)).mp hδ
  have hi := x_ip_pos i i
  have hx := weight_lb hv.upper i
  have hmul := mul_le_mul_of_nonneg_left hx (mul_nonneg (mul_nonneg P.gap.le hv.pos.le) hk.le)
  have hbound : R ≤ P.δ * η * K * weight ε i := by linarith only [hmul,hw]
  linarith only [hR i, mul_le_mul_of_nonneg_right hbound hi.le]

/-- The paper's explicit finite K criterion. -/
theorem Pure.dead_by_norm (h : Pure L (S j) s d) (hv : Valid L ε η)
    (hb : Basin L S) {K : ℕ} (hK : 0 < K)
    (hδ : 2 * norm₂ (S j).2 / (η * minWeight L ε * K) ≤ -s * (S j).1 - d) :
    off L (evolve L ε η S K j).2 :=
  h.dead_budget hv hb hK (fun i => by linarith only [l2_budget (S j).2 i]) hδ

theorem Pure.dead_by_l1 (h : Pure L (S j) s d) (hv : Valid L ε η)
    (hb : Basin L S) {K : ℕ} (hK : 0 < K)
    (hδ : norm₁ (S j).2 / (η * minWeight L ε * K) ≤ -s * (S j).1 - d) :
    off L (evolve L ε η S K j).2 :=
  h.dead_budget hv hb hK (l1_budget _) hδ

theorem Basin.eventual_off (hb : Basin L S) (hv : Valid L ε η) :
    ∃ K : ℕ, ∀ n ≥ K, ∀ k : Fin m, off L (evolve L ε η S n k).2 := by
  have row (k : Fin m) : ∃ K : ℕ, ∀ n ≥ K, off L (evolve L ε η S n k).2 := by
    rcases hb k with h | ⟨s,d,h⟩
    · refine ⟨0,fun n _ => ?_⟩
      rw [off_all h n]
      exact h
    · have hp := mul_pos h.gap (mul_pos hv.pos hv.min_pos)
      obtain ⟨K,hK⟩ := exists_nat_gt (norm₁ (S k).2 /
        ((-s * (S k).1 - d) * (η * minWeight L ε)))
      refine ⟨K+1, fun n hn => ?_⟩
      have hn₀ := lt_of_lt_of_le (Nat.zero_lt_succ K) hn
      have hn' : (K : ℝ) < (n : ℝ) := by exact_mod_cast (show K < n from hn)
      apply h.dead_by_l1 hv hb hn₀
      apply (div_le_iff₀ (mul_pos (mul_pos hv.pos hv.min_pos) (by exact_mod_cast hn₀))).mpr
      linarith only [(div_lt_iff₀ hp).mp (hK.trans hn')]
  choose K hK using row
  exact ⟨Finset.univ.sup K, fun n hn k =>
    hK k n ((Finset.le_sup (f := K) (Finset.mem_univ k)).trans hn)⟩

theorem Basin.finite_freezing (hb : Basin L S) (hv : Valid L ε η) :
    ∃ K : ℕ, ∀ n ≥ K, evolve L ε η S n = evolve L ε η S K := by
  obtain ⟨K,hK⟩ := hb.eventual_off hv
  refine ⟨K, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact (funext fun j => off_fixed (η := η) (ε := ε) (hK n hn j)).trans ih

#print axioms Pure.dead_by_norm
#print axioms Pure.dead_by_l1
#print axioms Basin.finite_freezing
end MAIS.CoinLine.Mixed
