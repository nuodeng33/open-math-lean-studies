module

public import StructureCompetition.Spacing.Grid
public import StructureCompetition.Spacing.Profile

/-!
# Equal-mass division points and simultaneous grid rounding

Rounding is controlled in the cumulative coordinate, where ideal
increments are constant. The error allowance is chosen before the
problem size. The first and last division points stay exactly on the walls.
-/

@[expose] public section

namespace StructureCompetition.Spacing

open Filter Topology Set MeasureTheory

variable {P : Problem} {g : ℝ → ℝ} {c d a : ℝ}

private lemma round_one (hg : Positive g) (ha : 0 < a)
    (hmin : ∀ z ∈ Icc (0:ℝ) 1, a ≤ g z) (hd : 0 < d)
    {S : Finset ℝ} (hw : 0 ∈ S ∧ 1 ∈ S) {k : ℕ}
    (hround : ∀ x ∈ Icc (0:ℝ) 1, ∃ y ∈ S, y ∈ Icc (0:ℝ) 1 ∧ (k:ℝ)*|y-x| ≤ d*a)
    {u : ℝ} (hu : 0 < u) (hsum : ((k:ℝ)+1)*u = total g) (i : ℕ) :
    ∃ y : ℝ, i ≤ k+1 → y ∈ S ∧ y ∈ Icc (0:ℝ) 1 ∧
      (i = 0 → y = 0) ∧ (i = k+1 → y = 1) ∧
      |(k:ℝ)*cumulative g y - (k:ℝ)*((i:ℝ)*u)| ≤ d := by
  by_cases hi : i ≤ k+1
  · by_cases h0 : i = 0
    · subst i
      refine ⟨0, fun _ => ⟨hw.1, unit_left, fun _ => rfl, by omega, ?_⟩⟩
      simpa using hd.le
    by_cases h1 : i = k+1
    · subst i
      refine ⟨1, fun _ => ⟨hw.2, unit_right, by omega, fun _ => rfl, ?_⟩⟩
      rw [Nat.cast_add, Nat.cast_one, hsum, total, sub_self, abs_zero]
      exact hd.le
    have hlu : (i:ℝ)*u ≤ total g := by
      rw [← hsum]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hu.le
    obtain ⟨x, hx, hx'⟩ := hg.exists_cut ⟨by positivity, hlu⟩
    obtain ⟨y, hy, hy', he⟩ := hround x hx
    refine ⟨y, fun _ => ⟨hy, hy', by omega, by omega, ?_⟩⟩
    rw [← hx', ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    apply (mul_le_mul_iff_of_pos_right ha).mp
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hg.cumulative_control hmin hx hy') (Nat.cast_nonneg k)).trans he
  · exact ⟨0, fun h => (hi h).elim⟩

private lemma rounded_menu (hg : Positive g) (ha : 0 < a)
    (hmin : ∀ z ∈ Icc (0:ℝ) 1, a ≤ g z) (hd : 0 < d)
    (hlo : d ≤ total g / 8) (hhi : d ≤ (1-total g)/4)
    {S : Finset ℝ} (hw : 0 ∈ S ∧ 1 ∈ S) {k : ℕ} (hk : 1 ≤ k)
    (hround : ∀ x ∈ Icc (0:ℝ) 1, ∃ y ∈ S, y ∈ Icc (0:ℝ) 1 ∧ (k:ℝ)*|y-x| ≤ d*a) :
    ∃ M : Menu, M.r = k ∧ (∀ i ≤ M.r+1, M.node i ∈ S) ∧
      ∀ i ≤ M.r, M.node i < M.node (i+1) ∧
        (k:ℝ) * (cumulative g (M.node (i+1)) - cumulative g (M.node i)) ≤ 1-2*d := by
  let u := total g / ((k:ℝ)+1)
  have ht := hg.total_pos
  have hu : 0 < u := div_pos ht (by positivity)
  have hsum : ((k:ℝ)+1)*u = total g := mul_div_cancel₀ _ (by positivity)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hu' : u ≤ (k:ℝ)*u := le_mul_of_one_le_left hu.le hk'
  choose y hy using round_one hg ha hmin hd hw hround hu hsum
  have step (i : ℕ) (hi : i ≤ k) :
      y i < y (i+1) ∧ (k:ℝ)*(cumulative g (y (i+1)) - cumulative g (y i)) ≤ 1-2*d := by
    obtain ⟨_, hi', _, _, ei⟩ := hy i (by omega)
    obtain ⟨_, hj', _, _, ej⟩ := hy (i+1) (by omega)
    obtain ⟨ei₁, ei₂⟩ := abs_le.mp ei
    obtain ⟨ej₁, ej₂⟩ := abs_le.mp ej
    push_cast at ej₁ ej₂
    constructor
    · by_contra! h
      have hle := mul_le_mul_of_nonneg_left (hg.strict.monotoneOn hj' hi' h)
        (Nat.cast_nonneg k : (0:ℝ) ≤ k)
      linarith
    · linarith
  let M : Menu := {
    r := k
    node := y
    left := (hy 0 (by omega)).2.2.1 rfl
    right := (hy (k+1) le_rfl).2.2.2.1 rfl
    ordered := fun i hi => (step i hi).1.le
    strict := fun i _ hi => (step i hi.le).1 }
  exact ⟨M, rfl, fun i hi => (hy i hi).1, step⟩

/-- Every level above the mass threshold supplies actual grid menus
of size exactly k, without coincident positions even at the ends. -/
theorem eventually_good_menu (hf : Fine P) (hg : Positive g) (ht : total g < 1)
    (hl : ThresholdLaw P c g) :
    ∀ᶠ N in atTop, ∃ M : Menu, P.Valid N M ∧ M.r = P.k N ∧
      (∀ i ≤ M.r, M.node i < M.node (i+1)) ∧ P.value N M ≤ c := by
  obtain ⟨a, B, ha, hB, hb⟩ := hg.bounds
  let d := min (total g / 8) ((1-total g)/4)
  have hd : 0 < d := lt_min (by linarith [hg.total_pos]) (by linarith)
  have he : 0 < d*a := mul_pos hd ha
  filter_upwards [hf.budget, hf.walls, hf.grow.eventually_ge_atTop 1,
    hf.mesh (d*a) he, hl B hB (d*a) he] with N hmin hw hk hr hlaw
  obtain ⟨M, hm, hgrid, hedges⟩ := rounded_menu hg ha (fun z hz => (hb z hz).1)
    hd (min_le_left _ _) (min_le_right _ _) hw hk hr
  have hv : P.Valid N M := ⟨hmin.trans_eq hm.symm, hm.le, hgrid⟩
  refine ⟨M, hv, hm, fun i hi => (hedges i hi).1, (P.value_le_iff N M c).mpr ?_⟩
  intro i hi
  obtain ⟨hlt, hmass⟩ := hedges i hi
  obtain ⟨z, hz, hz', hmean⟩ := hg.mean (M.node_mem (by omega : i ≤ M.r+1))
    (M.node_mem (by omega : i+1 ≤ M.r+1)) hlt.le
  have hlen : (P.k N:ℝ) * (M.node (i+1)-M.node i) ≤ (1-2*d) * g z := by
    rw [← hmean, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hmass (hg.pos z hz').le
  have hgap : (P.k N:ℝ)*(M.node (i+1)-M.node i) ≤ g z - d*a := by
    linarith [mul_le_mul_of_nonneg_left (hb z hz').1 hd.le]
  have hbd : (P.k N:ℝ)*(M.node (i+1)-M.node i) ≤ B := by linarith [(hb z hz').2]
  exact (hlaw _ _ _ (P.edge_of_valid N M hv hi) hlt hbd z hz).2 hgap

end StructureCompetition.Spacing
