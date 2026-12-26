module
public import DropUnion.FrameAndRotation
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Filter Topology Set Metric
noncomputable section

private lemma contOn_sum_finset {α ι : Type*} [TopologicalSpace α] {S : Set α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun a => ∑ i ∈ s, f i a) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : (fun a : α => ∑ i ∈ (∅ : Finset ι), f i a) = (fun _ => (0 : ℝ)) := by
      funext a; simp
    rw [heq]
    exact continuousOn_const
  | @insert j s hjs ih =>
    have hj : ContinuousOn (f j) S := hf j (Finset.mem_insert_self j s)
    have hs : ContinuousOn (fun a => ∑ i ∈ s, f i a) S :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun a => ∑ i ∈ insert j s, f i a) = (fun a => f j a + ∑ i ∈ s, f i a) := by
      funext a; exact Finset.sum_insert hjs
    rw [heq]
    exact hj.add hs

private lemma contOn_sum_E32 {α ι : Type*} [TopologicalSpace α] {S : Set α} (s : Finset ι)
    {f : ι → α → E32} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun a => ∑ i ∈ s, f i a) S := by
  rw [continuousOn_pi]
  intro k
  have heq : (fun a => (∑ i ∈ s, f i a) k) = (fun a => ∑ i ∈ s, f i a k) := by
    funext a; simp
  rw [heq]
  exact contOn_sum_finset s (fun i hi => (continuous_apply k).comp_continuousOn (hf i hi))

private def gsStep_raw (n : ℕ) (h : n < 8) (G : Fin 8 → E32) : E32 :=
  match n with
  | 0 => G 0
  | m + 1 => G ⟨m + 1, h⟩ - ∑ j : Fin (m + 1), dot33 (G ⟨m + 1, h⟩) (gsStep j.val G) • gsStep j.val G

private lemma gsStep_eq_raw (n : ℕ) (h : n < 8) (G : Fin 8 → E32) :
    gsStep n G = (norm33 (gsStep_raw n h G))⁻¹ • gsStep_raw n h G := by
  cases n with
  | zero => simp [gsStep, gsStep_raw]
  | succ m => simp [gsStep, gsStep_raw, h]

lemma gsStep_low_comb (G : Fin 8 → E32) :
    ∀ k, k < 8 → ∃ c : Fin 8 → ℝ,
      (∀ idx : Fin 8, k < idx.val → c idx = 0) ∧
      gsStep k G = ∑ idx : Fin 8, c idx • G idx := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rw [gsStep_eq_raw k hk G]
    let α := (norm33 (gsStep_raw k hk G))⁻¹
    cases k with
    | zero =>
      refine ⟨fun idx => if idx.val = 0 then α else 0, fun idx hgt => ?_, ?_⟩
      · have hne : idx.val ≠ 0 := by omega
        simp [hne]
      · simp only [gsStep_raw]
        rw [Finset.sum_eq_single (0 : Fin 8)]
        · simp [α]; rfl
        · intro idx _ hne
          have hval : idx.val ≠ 0 := fun h => hne (Fin.ext h)
          simp [hval]
        · intro hnot; exact (hnot (Finset.mem_univ 0)).elim
    | succ r =>
      have hsub : ∀ j : Fin (r + 1), ∃ c : Fin 8 → ℝ,
          (∀ idx : Fin 8, r < idx.val → c idx = 0) ∧
          gsStep j.val G = ∑ idx : Fin 8, c idx • G idx := by
        intro j
        obtain ⟨cj, hcj_hi, hcj_eq⟩ := ih j.val (by omega) (by omega)
        exact ⟨cj, fun idx hgt => hcj_hi idx (by omega), hcj_eq⟩
      choose cj hcj_hi hcj_eq using hsub
      let d : Fin (r + 1) → ℝ := fun j => dot33 (G ⟨r + 1, hk⟩) (gsStep j.val G)
      refine ⟨fun idx => α * ((if idx = ⟨r + 1, hk⟩ then 1 else 0) -
          ∑ j : Fin (r + 1), d j * cj j idx), fun idx hgt => ?_, ?_⟩
      · have hne : idx ≠ ⟨r + 1, hk⟩ := by
          intro h; subst h; dsimp at hgt; omega
        have hsum0 : ∑ j : Fin (r + 1), d j * cj j idx = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hcj_hi j idx (by omega), mul_zero]
        simp [hne, hsum0]
      · ext p
        simp only [gsStep_raw, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
        change α * (G ⟨r + 1, hk⟩ p - ∑ j : Fin (r + 1), d j * gsStep j.val G p) =
          ∑ idx : Fin 8, α * ((if idx = ⟨r + 1, hk⟩ then 1 else 0) -
            ∑ j : Fin (r + 1), d j * cj j idx) * G idx p
        have hG_lead : G ⟨r + 1, hk⟩ p =
            ∑ idx : Fin 8, (if idx = ⟨r + 1, hk⟩ then (1 : ℝ) else 0) * G idx p := by
          rw [Finset.sum_eq_single ⟨r + 1, hk⟩]
          · simp
          · intro idx _ hne; simp [hne]
          · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        have hG_sum : ∑ j : Fin (r + 1), d j * gsStep j.val G p =
            ∑ idx : Fin 8, (∑ j : Fin (r + 1), d j * cj j idx) * G idx p := by
          trans ∑ j : Fin (r + 1), ∑ idx : Fin 8, d j * (cj j idx * G idx p)
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [hcj_eq j]
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun idx _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
        rw [hG_lead, hG_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun idx _ => by ring

private lemma gsStep_raw_ne_zero_of_li {G : Fin 8 → E32}
    (hli : LinearIndependent ℝ G) :
    ∀ n (h : n < 8), gsStep_raw n h G ≠ 0 := by
  intro n h hzero
  cases n with
  | zero =>
    simp only [gsStep_raw] at hzero
    exact hli.ne_zero 0 hzero
  | succ m =>
    have hsub : ∀ j : Fin (m + 1), ∃ c : Fin 8 → ℝ,
        (∀ idx : Fin 8, m < idx.val → c idx = 0) ∧
        gsStep j.val G = ∑ idx : Fin 8, c idx • G idx := by
      intro j
      obtain ⟨cj, hcj_hi, hcj_eq⟩ := gsStep_low_comb G j.val (by omega)
      exact ⟨cj, fun idx hgt => hcj_hi idx (by omega), hcj_eq⟩
    choose cj hcj_hi hcj_eq using hsub
    let d : Fin (m + 1) → ℝ := fun j => dot33 (G ⟨m + 1, h⟩) (gsStep j.val G)
    let a : Fin 8 → ℝ := fun idx =>
      (if idx = ⟨m + 1, h⟩ then 1 else 0) - ∑ j : Fin (m + 1), d j * cj j idx
    have ha_zero : ∑ idx : Fin 8, a idx • G idx = 0 := by
      ext p
      have hp := congrFun hzero p
      simp only [gsStep_raw, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hp
      change ∑ idx : Fin 8, a idx * G idx p = 0
      have hG_lead : G ⟨m + 1, h⟩ p =
          ∑ idx : Fin 8, (if idx = ⟨m + 1, h⟩ then (1 : ℝ) else 0) * G idx p := by
        rw [Finset.sum_eq_single ⟨m + 1, h⟩]
        · simp
        · intro idx _ hne; simp [hne]
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      have hG_sum : ∑ j : Fin (m + 1), d j * gsStep j.val G p =
          ∑ idx : Fin 8, (∑ j : Fin (m + 1), d j * cj j idx) * G idx p := by
        trans ∑ j : Fin (m + 1), ∑ idx : Fin 8, d j * (cj j idx * G idx p)
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [hcj_eq j]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun idx _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      trans G ⟨m + 1, h⟩ p - ∑ j : Fin (m + 1), d j * gsStep j.val G p
      · dsimp [a]
        rw [hG_lead, hG_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun idx _ => by ring
      · exact hp
    have ha_val := Fintype.linearIndependent_iff.mp hli a ha_zero ⟨m + 1, h⟩
    have ha_one : a ⟨m + 1, h⟩ = 1 := by
      dsimp [a]
      have hsum0 : ∑ j : Fin (m + 1), d j * cj j ⟨m + 1, h⟩ = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hcj_hi j ⟨m + 1, h⟩ (by dsimp; omega), mul_zero]
      simp [hsum0]
    linarith only [ha_val, ha_one]

lemma gsStep_orthonormal {G : Fin 8 → E32} (hli : LinearIndependent ℝ G) :
    IsFrame8 (gramSchmidt8 G) := by
  have horth : ∀ n (hn : n < 8), normSq33 (gsStep n G) = 1 ∧
      ∀ m < n, dot33 (gsStep n G) (gsStep m G) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have hne := gsStep_raw_ne_zero_of_li hli n hn
      have hnsq_pos : 0 < normSq33 (gsStep_raw n hn G) :=
        lt_of_le_of_ne (normSq33_nonneg _) (Ne.symm ((normSq33_eq_zero_iff _).not.mpr hne))
      have hn_pos : 0 < norm33 (gsStep_raw n hn G) := Real.sqrt_pos.mpr hnsq_pos
      have hunit : normSq33 (gsStep n G) = 1 := by
        rw [gsStep_eq_raw n hn G]
        unfold normSq33
        rw [dot33_smul_left, dot33_smul_right, ← mul_assoc]
        change (norm33 (gsStep_raw n hn G))⁻¹ * (norm33 (gsStep_raw n hn G))⁻¹ *
          normSq33 (gsStep_raw n hn G) = 1
        have hsq : norm33 (gsStep_raw n hn G) ^ 2 = normSq33 (gsStep_raw n hn G) :=
          Real.sq_sqrt hnsq_pos.le
        field_simp [hn_pos.ne']
        exact hsq.symm
      refine ⟨hunit, fun m hm => ?_⟩
      cases n with
      | zero => omega
      | succ k =>
        rw [gsStep_eq_raw (k + 1) hn G, dot33_smul_left]
        suffices hraw0 : dot33 (gsStep_raw (k + 1) hn G) (gsStep m G) = 0 by
          rw [hraw0, mul_zero]
        simp only [gsStep_raw, dot33_sub_left]
        have hsum_dot : dot33 (∑ j : Fin (k + 1),
            dot33 (G ⟨k + 1, hn⟩) (gsStep j.val G) • gsStep j.val G) (gsStep m G) =
            dot33 (G ⟨k + 1, hn⟩) (gsStep m G) := by
          trans ∑ j : Fin (k + 1), dot33 (G ⟨k + 1, hn⟩) (gsStep j.val G) *
              dot33 (gsStep j.val G) (gsStep m G)
          · unfold dot33
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            trans ∑ idx : Fin 33, ∑ j : Fin (k + 1),
                (∑ k_1 : Fin 33, G ⟨k + 1, hn⟩ k_1 * gsStep j.val G k_1) *
                (gsStep j.val G idx * gsStep m G idx)
            · refine Finset.sum_congr rfl fun idx _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
          · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (k + 1))]
            · dsimp
              have hm1 := (ih m (by omega) (by omega)).1
              unfold normSq33 at hm1
              rw [hm1, mul_one]
            · intro j _ hjm
              have hne_val : j.val ≠ m := fun h => hjm (Fin.ext h)
              rcases lt_trichotomy j.val m with hlt | heq | hgt
              · have ho := (ih m (by omega) (by omega)).2 j.val hlt
                rw [dot33_comm (gsStep j.val G) (gsStep m G), ho, mul_zero]
              · exact (hne_val heq).elim
              · have ho := (ih j.val (by omega) (by omega)).2 m hgt
                rw [ho, mul_zero]
            · intro hnot; exact (hnot (Finset.mem_univ _)).elim
        change dot33 (G ⟨k + 1, hn⟩) (gsStep m G) -
          dot33 (∑ j : Fin (k + 1), dot33 (G ⟨k + 1, hn⟩) (gsStep j.val G) • gsStep j.val G) (gsStep m G) = 0
        rw [hsum_dot, sub_self]
  intro i j
  unfold gramSchmidt8
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · have hij : i ≠ j := fun h => by subst h; omega
    simp only [hij, ↓reduceIte]
    rw [dot33_comm]
    exact (horth j.val j.isLt).2 i.val hlt
  · have hij : i = j := Fin.ext heq
    subst hij
    simp only [↓reduceIte]
    exact (horth i.val i.isLt).1
  · have hij : i ≠ j := fun h => by subst h; omega
    simp only [hij, ↓reduceIte]
    exact (horth i.val i.isLt).2 j.val hgt

lemma contOn_gramSchmidt8 {S : Set (Fin 8 → E32)}
    (hli : ∀ G ∈ S, LinearIndependent ℝ G) :
    ContinuousOn gramSchmidt8 S := by
  rw [continuousOn_pi]
  intro i
  suffices hall : ∀ n (hn : n < 8), ContinuousOn (fun G => gsStep n G) S by
    exact hall i.val i.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hcont_raw : ContinuousOn (fun G => gsStep_raw n hn G) S := by
      cases n with
      | zero => exact (continuous_apply (0 : Fin 8)).continuousOn
      | succ m =>
        have hc_top : ContinuousOn (fun G : Fin 8 → E32 => G ⟨m + 1, hn⟩) S :=
          (continuous_apply (⟨m + 1, hn⟩ : Fin 8)).continuousOn
        refine hc_top.sub (contOn_sum_E32 Finset.univ fun j _ => ?_)
        have ihj := ih j.val (by omega) (by omega)
        have hdot : ContinuousOn (fun G => dot33 (G ⟨m + 1, hn⟩) (gsStep j.val G)) S := by
          unfold dot33
          refine contOn_sum_finset Finset.univ fun k _ => ?_
          exact ((continuous_apply k).comp_continuousOn hc_top).mul
            ((continuous_apply k).comp_continuousOn ihj)
        exact hdot.smul ihj
    have hcont_norm : ContinuousOn (fun G => (norm33 (gsStep_raw n hn G))⁻¹) S := by
      apply ContinuousOn.inv₀
      · unfold norm33 normSq33 dot33
        refine Continuous.comp_continuousOn Real.continuous_sqrt ?_
        refine contOn_sum_finset Finset.univ fun k _ => ?_
        have hk := (continuous_apply k).comp_continuousOn hcont_raw
        exact hk.mul hk
      · intro G hG h0
        unfold norm33 at h0
        have hnsq := (Real.sqrt_eq_zero (normSq33_nonneg _)).mp h0
        exact gsStep_raw_ne_zero_of_li (hli G hG) n hn ((normSq33_eq_zero_iff _).mp hnsq)
    have heq : Set.EqOn (fun G => gsStep n G)
        (fun G => (norm33 (gsStep_raw n hn G))⁻¹ • gsStep_raw n hn G) S :=
      fun G _ => gsStep_eq_raw n hn G
    exact (hcont_norm.smul hcont_raw).congr heq


end
end MultiplicationBudget.DropUnion
