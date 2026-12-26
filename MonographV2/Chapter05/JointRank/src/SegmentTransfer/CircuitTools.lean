import SegmentTransfer.AlgebraCore
import SegmentTransfer.OverheadBounds

/-!
# Reusable Symbolic Circuit Building Blocks (`CircuitTools`)

Provides general-purpose `Reachable` and `Circuit.Regular` combinators used by
`ScheduleBuild.lean` and `JointRank.lean`:
1. `Schedule.map` and `Regular.reindex`: transport `Circuit.Regular` along any equivalence `σ ≃ τ`.
2. `reachable_powers_seq`: compute `u^0, u^1, ..., u^K` in `K` gates.
3. `reachable_geometric_sum`: compute `∑ l ∈ Finset.range M, u^l` in `≤ 3 * Nat.log 2 M` gates.
4. `reachable_block_poly`: build any polynomial `∑ d ∈ Finset.range w, C (c d) * X^d`
   from `{1, X, ..., X^{a-1}}` and `X^a` in `up w a` gates.
5. `reachable_shifted_block`: shift a block polynomial by `X^start` in `up w a + 1` gates.
6. `reachable_paired_sum`: pair up `k` parametric sides `T_0, ..., T_{k-1}` with offsets
   `p_0, ..., p_{k-1}` via `corrected` in `(k + 1) / 2` gates, with exact `baseVal` and `tangent`.
-/

namespace MultiplicationBudget.BudgetAsymptotics.SegmentTransfer

open MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.BudgetAsymptotics.Segment
open Polynomial
noncomputable section

/-! ## Section 1: `Schedule.map` and `Regular.reindex` -/

/-- Functoriality of `Schedule` along any ring homomorphism `φ : R →+* S`. -/
lemma schedule_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {r n : ℕ} {ε : R} {V : Register R} {W : Register S} {p : R[X]}
    (h : Schedule r ε V n p)
    (hVW : ∀ q ∈ V, q.map φ ∈ W) :
    Schedule r (φ ε) W n (p.map φ) := by
  induction h generalizing W with
  | finish hp =>
    exact .finish (hVW _ hp)
  | @gate _ _ _ f g hf hg cap _ ih =>
    have hfg : (f.map φ * g.map φ).natDegree ≤ r := by
      rw [← Polynomial.map_mul]
      exact natDegree_map_le.trans cap
    refine .gate (hVW _ hf) (hVW _ hg) hfg (ih fun q hq => ?_)
    obtain ⟨g₀, hg₀, c, rfl⟩ := split_mem hq
    rw [Polynomial.map_add, Polynomial.map_smul, Polynomial.map_mul]
    exact Submodule.add_mem _ (old_mem (hVW _ hg₀)) (Submodule.smul_mem _ (φ c) (new_mem _ _))
  | @step _ _ _ A D F G ha hd had hf hg cap _ ih =>
    have had' : A.map φ * D.map φ ∈ W := by
      rw [← Polynomial.map_mul]
      exact hVW _ had
    have hcap' : ((A.map φ + (φ ε) • G.map φ) * (D.map φ + (φ ε) • F.map φ)).natDegree ≤ r := by
      have heq : (A.map φ + (φ ε) • G.map φ) * (D.map φ + (φ ε) • F.map φ) =
          ((A + ε • G) * (D + ε • F)).map φ := by
        simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_smul]
      rw [heq]
      exact natDegree_map_le.trans cap
    refine .step (hVW _ ha) (hVW _ hd) had' (hVW _ hf) (hVW _ hg) hcap' (ih fun q hq => ?_)
    obtain ⟨g₀, hg₀, c, rfl⟩ := split_mem hq
    rw [Polynomial.map_add, Polynomial.map_smul]
    have hcorr : (corrected ε A D F G).map φ =
        corrected (φ ε) (A.map φ) (D.map φ) (F.map φ) (G.map φ) := by
      simp only [corrected, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_smul]
    rw [hcorr]
    exact Submodule.add_mem _ (old_mem (hVW _ hg₀)) (Submodule.smul_mem _ (φ c) (new_mem _ _))

lemma start_map_le {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    ∀ q ∈ start R, q.map φ ∈ start S := by
  intro q hq
  induction hq using Submodule.span_induction with
  | mem p hp =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    apply Submodule.subset_span
    rcases hp with rfl | rfl <;> simp
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [Polynomial.map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => rw [Polynomial.map_smul]; exact Submodule.smul_mem _ (φ c) ih

/-- Slope commutes with `MvPolynomial.rename e` for an equivalence `e : σ ≃ τ`. -/
lemma slope_rename {σ τ : Type*} [Fintype σ] [Fintype τ] (e : σ ≃ τ)
    (f : Param σ) (v : Point τ) :
    slope (MvPolynomial.rename e f) v = slope f (v ∘ e) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp [slope_constant]
  | add p q ihp ihq =>
    simp [map_add, slope_add, ihp, ihq]
  | mul_X p i ihp =>
    simp only [map_mul, MvPolynomial.rename_X, slope_mul, slope_X]
    have hconst : MvPolynomial.constantCoeff (MvPolynomial.rename e p) =
        MvPolynomial.constantCoeff p := by
      rw [← MvPolynomial.eval_zero, ← MvPolynomial.eval_zero, MvPolynomial.eval_rename]
      congr 1
    simp [hconst, MvPolynomial.constantCoeff_X]

/-- Transport `Circuit.Regular` across any finite type equivalence `e : σ ≃ τ`. -/
theorem Regular.reindex {σ τ : Type*} [Fintype σ] [Fintype τ] (e : σ ≃ τ)
    {r n : ℕ} {eps : σ} {p : (Param σ)[X]}
    (h : Regular r n eps p) :
    Regular r n (e eps) (p.map (MvPolynomial.rename e).toRingHom) where
  run := by
    have hr := schedule_map (MvPolynomial.rename e).toRingHom h.run (start_map_le _)
    simpa [MvPolynomial.rename_X] using hr
  bounded := natDegree_map_le.trans h.bounded
  center := by
    funext j
    have h0 := congrFun h.center j
    change MvPolynomial.eval (0 : Point τ) ((p.map (MvPolynomial.rename e).toRingHom).coeff j.val) = 0
    rw [Polynomial.coeff_map]; exact (MvPolynomial.eval_rename _ _ _).trans h0
    
  derivative := by
    intro y
    obtain ⟨v, hve, hv⟩ := h.derivative y
    refine ⟨v ∘ e.symm, by simp [hve], ?_⟩
    funext j
    change slope ((p.map (MvPolynomial.rename e).toRingHom).coeff j.val) (v ∘ e.symm) = y j
    rw [Polynomial.coeff_map]; change slope (MvPolynomial.rename e (p.coeff j.val)) (v ∘ e.symm) = y j; rw [slope_rename]
    have hcomp : (v ∘ e.symm) ∘ e = v := by
      funext x; simp
    rw [hcomp]
    exact congrFun hv j

/-! ## Section 2: Sequential Powers & Binary Geometric Sums -/

/-- Compute `u^0, u^1, ..., u^K` in `K` gates from `1 ∈ V` and `u ∈ V`, provided `K * u.natDegree ≤ r`. -/
lemma reachable_powers_seq {R : Type*} [CommRing R] {r : ℕ} {ε : R}
    {V : Register R} {u : R[X]} (h1 : (1 : R[X]) ∈ V) (hu : u ∈ V)
    (K : ℕ) (hdeg : K * u.natDegree ≤ r) :
    ∃ W : Register R, Reachable r ε V W K ∧ ∀ j ≤ K, u ^ j ∈ W := by
  induction K with
  | zero =>
    refine ⟨V, .refl V, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0; simpa using h1
  | succ k ih =>
    have hk : k * u.natDegree ≤ r := (Nat.mul_le_mul_right _ (Nat.le_succ k)).trans hdeg
    obtain ⟨W, hreach, hmem⟩ := ih hk
    have huk : u ^ k ∈ W := hmem k le_rfl
    have huW : u ∈ W := hreach.le hu
    have hcap : (u ^ k * u).natDegree ≤ r := by
      rw [← pow_succ]
      exact natDegree_pow_le.trans hdeg
    refine ⟨adjoin W (u ^ k * u), hreach.trans (.single_gate huk huW hcap), fun j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · rw [pow_succ]; exact new_mem _ _
    · exact old_mem (hmem j (Nat.lt_succ_iff.mp hlt))

/-- Binary doubling for geometric sums: compute BOTH `u^M` and `∑ l ∈ Finset.range M, u^l`
in at most `3 * Nat.log 2 M` gates when `M ≥ 1` and `M * u.natDegree ≤ r`. -/
lemma reachable_geometric_sum {R : Type*} [CommRing R] {r : ℕ} {ε : R}
    {V : Register R} {u : R[X]} (h1 : (1 : R[X]) ∈ V) (hu : u ∈ V)
    (M : ℕ) (hM1 : 1 ≤ M) (hdeg : M * u.natDegree ≤ r) :
    ∃ (W : Register R) (n : ℕ), n ≤ 3 * Nat.log 2 M ∧
      Reachable r ε V W n ∧ u ^ M ∈ W ∧ (∑ l ∈ Finset.range M, u ^ l) ∈ W := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases h1M : M = 1
    · subst h1M
      exact ⟨V, 0, by simp, .refl V, by simpa using hu, by simpa using h1⟩
    · set half := M / 2
      have hhalf_ge : 1 ≤ half := by omega
      have hhalf_lt : half < M := Nat.div_lt_self (by omega) (by decide)
      have hhalf_deg : half * u.natDegree ≤ r :=
        (Nat.mul_le_mul_right _ (Nat.le_of_lt hhalf_lt)).trans hdeg
      obtain ⟨W₁, n₁, hn₁, hreach₁, hpow₁, hsum₁⟩ := ih half hhalf_lt hhalf_ge hhalf_deg
      set G_half : R[X] := ∑ l ∈ Finset.range half, u ^ l
      have hG_deg : G_half.natDegree ≤ (half - 1) * u.natDegree := by
        refine natDegree_sum_le_of_forall_le _ _ fun l hl => ?_
        have hl' := Finset.mem_range.mp hl
        exact natDegree_pow_le.trans (Nat.mul_le_mul_right _ (by omega))
      have hcap1 : (u ^ half * G_half).natDegree ≤ r := by
        refine natDegree_mul_le.trans ((Nat.add_le_add natDegree_pow_le hG_deg).trans ?_)
        have : half + (half - 1) ≤ M := by omega
        calc half * u.natDegree + (half - 1) * u.natDegree
            = (half + (half - 1)) * u.natDegree := by ring
          _ ≤ M * u.natDegree := Nat.mul_le_mul_right _ this
          _ ≤ r := hdeg
      set W₂ := adjoin W₁ (u ^ half * G_half)
      have hreach₂ : Reachable r ε V W₂ (n₁ + 1) :=
        hreach₁.trans (.single_gate hpow₁ hsum₁ hcap1)
      have hG2_eq : ∑ l ∈ Finset.range (2 * half), u ^ l = G_half + u ^ half * G_half := by
        rw [two_mul, Finset.sum_range_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun l _ => by rw [pow_add]
      have hG2_mem : (∑ l ∈ Finset.range (2 * half), u ^ l) ∈ W₂ := by
        rw [hG2_eq]
        exact Submodule.add_mem _ (old_mem hsum₁) (new_mem _ _)
      have hcap2 : (u ^ half * u ^ half).natDegree ≤ r := by
        rw [← pow_add, ← two_mul]
        exact natDegree_pow_le.trans ((Nat.mul_le_mul_right _ (by omega)).trans hdeg)
      set W₃ := adjoin W₂ (u ^ half * u ^ half)
      have hreach₃ : Reachable r ε V W₃ (n₁ + 2) :=
        hreach₂.trans (.single_gate (old_mem hpow₁) (old_mem hpow₁) hcap2)
      have hpow2_mem : u ^ (2 * half) ∈ W₃ := by
        rw [two_mul, pow_add]; exact new_mem _ _
      have hlog_step : Nat.log 2 half + 1 = Nat.log 2 M := by
        have hM2 : 2 ≤ M := by omega
        have hlog1 : 1 ≤ Nat.log 2 M := Nat.le_log_of_pow_le (by decide) (by omega)
        have := Nat.log_div_base 2 M
        dsimp only [half]; omega
      rcases Nat.mod_two_eq_zero_or_one M with heven | hodd
      · have hM_eq : M = 2 * half := by omega
        refine ⟨W₃, n₁ + 2, by omega, hreach₃, ?_, ?_⟩
        · rw [hM_eq]; exact hpow2_mem
        · rw [hM_eq]; exact old_mem hG2_mem
      · have hM_eq : M = 2 * half + 1 := by omega
        have hcap3 : (u ^ (2 * half) * u).natDegree ≤ r := by
          rw [← pow_succ, ← hM_eq]
          exact natDegree_pow_le.trans hdeg
        have huW₃ : u ∈ W₃ := hreach₃.le hu
        set W₄ := adjoin W₃ (u ^ (2 * half) * u)
        have hreach₄ : Reachable r ε V W₄ (n₁ + 3) :=
          hreach₃.trans (.single_gate hpow2_mem huW₃ hcap3)
        refine ⟨W₄, n₁ + 3, by omega, hreach₄, ?_, ?_⟩
        · rw [hM_eq, pow_succ]; exact new_mem _ _
        · rw [hM_eq, Finset.sum_range_succ]
          exact Submodule.add_mem _ (old_mem (old_mem hG2_mem)) (old_mem hpow2_mem)

/-! ## Section 3: Direct-Coefficient Block Polynomials (for Cell Gaps & Top Block) -/

/-- Build any polynomial `∑ d ∈ Finset.range w, C (c d) * X^d` using Horner in `X^a`
from `{X^0, ..., X^{a-1}} ⊆ V` and `X^a ∈ V`, in `up w a` gates, provided `w ≤ r + 1`. -/
lemma reachable_block_poly {R : Type*} [CommRing R] {r : ℕ} {ε : R}
    {V : Register R} {a : ℕ} (ha : 0 < a)
    (hinit : ∀ j < a, (X : R[X]) ^ j ∈ V)
    (hXa : (X : R[X]) ^ a ∈ V)
    (w : ℕ) (hw : w ≤ r + 1) (c : ℕ → R) :
    ∃ W : Register R, Reachable r ε V W (up w a) ∧
      (∑ d ∈ Finset.range w, C (c d) * (X : R[X]) ^ d) ∈ W := by
  let numBlocks := up w a
  let blk : ℕ → R[X] := fun b =>
    ∑ j ∈ Finset.range a,
      if b * a + j < w then C (c (b * a + j)) * (X : R[X]) ^ j else 0
  have hblk_mem : ∀ b < numBlocks, blk b ∈ V := by
    intro b _
    refine Submodule.sum_mem _ fun j hj => ?_
    split_ifs
    · rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (hinit j (Finset.mem_range.mp hj))
    · exact Submodule.zero_mem _
  have hblk_deg : ∀ b < numBlocks, (blk b).natDegree + b * a ≤ r := by
    intro b hb
    have hlt : b * a < w := by
      by_contra hge
      have hba : w ≤ b * a := by omega
      have hup_lt : up w a < b + 1 := by
        unfold up
        exact (Nat.div_lt_iff_lt_mul ha).mpr (by
          have : (b + 1) * a = b * a + a := by ring
          omega)
      have hup_le : up w a ≤ b := Nat.lt_succ_iff.mp hup_lt
      omega
    have hle : (blk b).natDegree ≤ w - 1 - b * a := by
      refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      split_ifs with hjw
      · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
      · simp
    omega
  obtain ⟨W, hreach, hmem⟩ := reachable_horner hXa numBlocks blk hblk_mem hblk_deg
  refine ⟨W, hreach, ?_⟩
  have heq : ∑ b ∈ Finset.range numBlocks, blk b * ((X : R[X]) ^ a) ^ b =
      ∑ d ∈ Finset.range w, C (c d) * (X : R[X]) ^ d := by
    have hw_le : w ≤ numBlocks * a := by
      have := (up_bounds w a ha).1
      linarith
    have hsplit : ∑ b ∈ Finset.range numBlocks, blk b * ((X : R[X]) ^ a) ^ b =
        ∑ d ∈ Finset.range (numBlocks * a),
          if d < w then C (c d) * (X : R[X]) ^ d else 0 := by
      have h1 : ∀ b, blk b * ((X : R[X]) ^ a) ^ b =
          ∑ j ∈ Finset.range a,
            if b * a + j < w then C (c (b * a + j)) * (X : R[X]) ^ (b * a + j) else 0 := by
        intro b
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · rw [← pow_mul, mul_assoc, ← pow_add, add_comm j (a * b), mul_comm a b]
        · simp
      simp_rw [h1]
      clear h1
      induction numBlocks with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add]
    rw [hsplit]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (numBlocks * a)).filter (fun d => d < w) = Finset.range w := by
      ext d; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt]
  rwa [← heq]

/-- Build a shifted direct-coefficient block `X^start * ∑ d ∈ Finset.range w, C (c d) * X^d`
in `up w a + 1` gates, provided `start + w ≤ r + 1`. -/
lemma reachable_shifted_block {R : Type*} [CommRing R] {r : ℕ} {ε : R}
    {V : Register R} {a : ℕ} (ha : 0 < a)
    (hinit : ∀ j < a, (X : R[X]) ^ j ∈ V)
    (hXa : (X : R[X]) ^ a ∈ V)
    (start w : ℕ) (hXstart : (X : R[X]) ^ start ∈ V)
    (hw : start + w ≤ r + 1) (c : ℕ → R) :
    ∃ W : Register R, Reachable r ε V W (up w a + 1) ∧
      ((X : R[X]) ^ start * ∑ d ∈ Finset.range w, C (c d) * (X : R[X]) ^ d) ∈ W := by
  obtain ⟨W₁, hreach₁, hmem₁⟩ := reachable_block_poly (r := r) ha hinit hXa w (by omega) c
  set P : R[X] := ∑ d ∈ Finset.range w, C (c d) * (X : R[X]) ^ d
  have hcap : ((X : R[X]) ^ start * P).natDegree ≤ r := by
    by_cases hw0 : w = 0
    · subst hw0; simp [P]
    · have h1 : P.natDegree ≤ w - 1 := by
        refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
        have hd' := Finset.mem_range.mp hd
        exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
      exact natDegree_mul_le.trans ((Nat.add_le_add (natDegree_X_pow_le start) h1).trans (by omega))
  exact ⟨adjoin W₁ ((X : R[X]) ^ start * P),
    hreach₁.trans (.single_gate (hreach₁.le hXstart) hmem₁ hcap), new_mem _ _⟩

/-! ## Section 4: Degree Bounds on `corrected` and Paired Products -/

lemma natDegree_corrected_le {R : Type*} [CommRing R] (ε : R) (A D F G : R[X]) {d : ℕ}
    (h1 : (A * F).natDegree ≤ d) (h2 : (D * G).natDegree ≤ d) (h3 : (F * G).natDegree ≤ d) :
    (corrected ε A D F G).natDegree ≤ d := by
  unfold corrected
  exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le h1 h2))
    ((natDegree_smul_le _ _).trans h3))

lemma natDegree_raw_step_le {R : Type*} [CommRing R] (ε : R) (A D F G : R[X]) {dA dD dF dG r : ℕ}
    (hA : A.natDegree ≤ dA) (hD : D.natDegree ≤ dD)
    (hF : F.natDegree ≤ dF) (hG : G.natDegree ≤ dG)
    (hcap : max dA dG + max dD dF ≤ r) :
    ((A + ε • G) * (D + ε • F)).natDegree ≤ r := by
  refine natDegree_mul_le.trans ?_
  have h1 : (A + ε • G).natDegree ≤ max dA dG :=
    (natDegree_add_le _ _).trans (max_le_max hA ((natDegree_smul_le _ _).trans hG))
  have h2 : (D + ε • F).natDegree ≤ max dD dF :=
    (natDegree_add_le _ _).trans (max_le_max hD ((natDegree_smul_le _ _).trans hF))
  exact (Nat.add_le_add h1 h2).trans hcap

/-- Pair `k` sides `T 0, ..., T (k-1)` with offsets `p 0, ..., p (k-1)` and common shift `A`:
computes a polynomial `S` in `(k + 1) / 2` gates whose `baseVal` and `tangent` equal
`∑ j ∈ Finset.range k, X^{A + p j} * (baseVal / tangent)(T j)` and whose degree is `≤ dOut`. -/
lemma reachable_paired_sum {σ : Type*} [Fintype σ] {r : ℕ} {eps : σ}
    {V : Register (Param σ)} (A dT dOut : ℕ)
    (k : ℕ) (T : ℕ → (Param σ)[X]) (p : ℕ → ℕ)
    (hT : ∀ j < k, T j ∈ V)
    (hTdeg : ∀ j < k, (T j).natDegree ≤ dT)
    (hXp : ∀ j < k, ((X : (Param σ)[X]) ^ (A + p j)) ∈ V)
    (hX0 : (X : (Param σ)[X]) ^ A ∈ V)
    (hXpair : ∀ j, 2 * j + 1 < k →
      ((X : (Param σ)[X]) ^ (A + p (2 * j + 1)) * (X : (Param σ)[X]) ^ (A + p (2 * j))) ∈ V)
    (hXodd : ∀ j, 2 * j < k →
      ((X : (Param σ)[X]) ^ A * (X : (Param σ)[X]) ^ (A + p (2 * j))) ∈ V)
    (hlin : ∀ j < k, A + p j + dT ≤ dOut)
    (hquad : 2 * dT ≤ dOut)
    (hraw_pair : ∀ j, 2 * j + 1 < k →
      max (A + p (2 * j + 1)) dT + max (A + p (2 * j)) dT ≤ r)
    (hraw_odd : ∀ j, 2 * j < k →
      max A dT + (A + p (2 * j)) ≤ r) :
    ∃ (W : Register (Param σ)) (S : (Param σ)[X]),
      Reachable r (MvPolynomial.X eps : Param σ) V W ((k + 1) / 2) ∧ S ∈ W ∧
      baseVal S = ∑ j ∈ Finset.range k, (X : ℝ[X]) ^ (A + p j) * baseVal (T j) ∧
      (∀ v : Point σ, v eps = 0 →
        tangent S v = ∑ j ∈ Finset.range k, (X : ℝ[X]) ^ (A + p j) * tangent (T j) v) ∧
      S.natDegree ≤ dOut := by
  induction k using Nat.strong_induction_on generalizing V T p with
  | ind k ih =>
    match k with
    | 0 =>
      exact ⟨V, 0, .refl V, Submodule.zero_mem _, by simp [baseVal],
        fun _ _ => by simp [tangent], by simp⟩
    | 1 =>
      set P₀ := corrected (MvPolynomial.X eps : Param σ)
        ((X : (Param σ)[X]) ^ A) ((X : (Param σ)[X]) ^ (A + p 0)) 0 (T 0)
      have hcap0 : (((X : (Param σ)[X]) ^ A + (MvPolynomial.X eps : Param σ) • T 0) *
          ((X : (Param σ)[X]) ^ (A + p 0) + (MvPolynomial.X eps : Param σ) • (0 : (Param σ)[X]))).natDegree ≤ r := by
        refine natDegree_raw_step_le (dF := 0) _ _ _ (0 : (Param σ)[X]) _ (natDegree_X_pow_le (R := Param σ) _) (natDegree_X_pow_le (R := Param σ) _)
          (by simp) (hTdeg 0 (by omega)) ?_
        have := hraw_odd 0 (by omega)
        simpa using this
      have hdeg0 : P₀.natDegree ≤ dOut := by
        refine natDegree_corrected_le _ _ _ _ _ (by simp)
          (natDegree_mul_le.trans ((Nat.add_le_add (natDegree_X_pow_le (R := Param σ) _) (hTdeg 0 (by omega))).trans (hlin 0 (by omega))))
          (by simp)
      refine ⟨adjoin V P₀, P₀,
        .single_step hX0 (hXp 0 (by omega)) (hXodd 0 (by omega)) (Submodule.zero_mem _)
          (hT 0 (by omega)) hcap0,
        new_mem _ _, ?_, ?_, hdeg0⟩
      · dsimp only [P₀]; rw [baseVal_corrected]; simp [baseVal]
      · intro v hv
        have hmap : ∀ e : ℕ, ((X : ℝ[X]) ^ e).map (MvPolynomial.C : ℝ →+* Param σ) = (X : (Param σ)[X]) ^ e := by
          intro e; simp
        have hP0_rw : P₀ = corrected (MvPolynomial.X eps : Param σ)
            (((X : ℝ[X]) ^ A).map MvPolynomial.C)
            (((X : ℝ[X]) ^ (A + p 0)).map MvPolynomial.C) 0 (T 0) := by
          simp [P₀, hmap]
        rw [hP0_rw, tangent_corrected_fixed _ _ _ _ hv]
        simp [tangent]
    | k' + 2 =>
      set P₀ := corrected (MvPolynomial.X eps : Param σ)
        ((X : (Param σ)[X]) ^ (A + p 1)) ((X : (Param σ)[X]) ^ (A + p 0)) (T 1) (T 0)
      have hcap0 : (((X : (Param σ)[X]) ^ (A + p 1) + (MvPolynomial.X eps : Param σ) • T 0) *
          ((X : (Param σ)[X]) ^ (A + p 0) + (MvPolynomial.X eps : Param σ) • T 1)).natDegree ≤ r :=
        natDegree_raw_step_le _ _ _ _ _ (natDegree_X_pow_le _) (natDegree_X_pow_le _)
          (hTdeg 1 (by omega)) (hTdeg 0 (by omega)) (hraw_pair 0 (by omega))
      have hdeg0 : P₀.natDegree ≤ dOut := by
        refine natDegree_corrected_le _ _ _ _ _
          (natDegree_mul_le.trans ((Nat.add_le_add (natDegree_X_pow_le _) (hTdeg 1 (by omega))).trans (hlin 1 (by omega))))
          (natDegree_mul_le.trans ((Nat.add_le_add (natDegree_X_pow_le (R := Param σ) _) (hTdeg 0 (by omega))).trans (hlin 0 (by omega))))
          (natDegree_mul_le.trans ((Nat.add_le_add (hTdeg 1 (by omega)) (hTdeg 0 (by omega))).trans (by omega)))
      set V₁ := adjoin V P₀
      have hstep0 : Reachable r (MvPolynomial.X eps : Param σ) V V₁ 1 :=
        .single_step (hXp 1 (by omega)) (hXp 0 (by omega)) (hXpair 0 (by omega))
          (hT 1 (by omega)) (hT 0 (by omega)) hcap0
      obtain ⟨W, S_rest, hreach_rest, hS_mem, hbase_rest, htan_rest, hdeg_rest⟩ :=
        ih k' (by omega) (V := V₁) (fun j => T (j + 2)) (fun j => p (j + 2))
          (fun j hj => old_mem (hT (j + 2) (by omega)))
          (fun j hj => hTdeg (j + 2) (by omega))
          (fun j hj => old_mem (hXp (j + 2) (by omega)))
          (old_mem hX0)
          (fun j hj => by
            have := hXpair (j + 1) (by omega)
            simpa only [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega,
              show 2 * (j + 1) = 2 * j + 2 by omega] using old_mem this)
          (fun j hj => by
            have := hXodd (j + 1) (by omega)
            simpa only [show 2 * (j + 1) = 2 * j + 2 by omega] using old_mem this)
          (fun j hj => hlin (j + 2) (by omega))
          (fun j hj => by
            have := hraw_pair (j + 1) (by omega)
            simpa only [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega,
              show 2 * (j + 1) = 2 * j + 2 by omega] using this)
          (fun j hj => by
            have := hraw_odd (j + 1) (by omega)
            simpa only [show 2 * (j + 1) = 2 * j + 2 by omega] using this)
      have hcnt : 1 + (k' + 1) / 2 = (k' + 2 + 1) / 2 := by omega
      refine ⟨W, P₀ + S_rest, hcnt ▸ hstep0.trans hreach_rest,
        Submodule.add_mem _ (hreach_rest.le (new_mem _ _)) hS_mem, ?_, ?_, ?_⟩
      · rw [baseVal_add, hbase_rest]
        have hP0_base : baseVal P₀ =
            (X : ℝ[X]) ^ (A + p 1) * baseVal (T 1) + (X : ℝ[X]) ^ (A + p 0) * baseVal (T 0) := by
          dsimp only [P₀]; rw [baseVal_corrected]; simp [baseVal]
        rw [hP0_base, show k' + 2 = 2 + k' by omega, Finset.sum_range_add]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have hshift : ∑ j ∈ Finset.range k', (X : ℝ[X]) ^ (A + p (2 + j)) * baseVal (T (2 + j)) =
            ∑ j ∈ Finset.range k', (X : ℝ[X]) ^ (A + p (j + 2)) * baseVal (T (j + 2)) :=
          Finset.sum_congr rfl fun j _ => by rw [add_comm 2 j]
        rw [hshift]; ring
      · intro v hv
        rw [tangent_add, htan_rest v hv]
        have hmap : ∀ e : ℕ, ((X : ℝ[X]) ^ e).map (MvPolynomial.C : ℝ →+* Param σ) = (X : (Param σ)[X]) ^ e := by
          intro e; simp
        have hP0_rw : P₀ = corrected (MvPolynomial.X eps : Param σ)
            (((X : ℝ[X]) ^ (A + p 1)).map MvPolynomial.C)
            (((X : ℝ[X]) ^ (A + p 0)).map MvPolynomial.C) (T 1) (T 0) := by
          simp [P₀, hmap]
        rw [hP0_rw, tangent_corrected_fixed _ _ _ _ hv,
            show k' + 2 = 2 + k' by omega, Finset.sum_range_add]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        have hshift : ∑ j ∈ Finset.range k', (X : ℝ[X]) ^ (A + p (2 + j)) * tangent (T (2 + j)) v =
            ∑ j ∈ Finset.range k', (X : ℝ[X]) ^ (A + p (j + 2)) * tangent (T (j + 2)) v :=
          Finset.sum_congr rfl fun j _ => by rw [add_comm 2 j]
        rw [hshift]; ring
      · exact (natDegree_add_le _ _).trans (max_le hdeg0 hdeg_rest)

end
end MultiplicationBudget.BudgetAsymptotics.SegmentTransfer
