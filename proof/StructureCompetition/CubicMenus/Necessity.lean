module

public import StructureCompetition.CubicMenus.Signs

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

variable {x : Fin n → ℝ} {w : ℝ} {p q : ℕ}

/-- Adversarial test on an outer interval. -/
def EndTest (n : ℕ) (b t w : ℝ) (p : ℕ) : Prop :=
  ∃ u : ℕ, 1 ≤ u ∧ u ≤ n-p ∧ signCost b t w p u ≤ 1

/-- The two signs share the same mass budget. -/
def GapTest (n : ℕ) (b t w : ℝ) (p q : ℕ) : Prop :=
  ∃ u v : ℕ, 1 ≤ u ∧ 1 ≤ v ∧ u+v ≤ q-p ∧
    signCost b t w p u + signCost b t w (n-q) v ≤ 1

def Adjacent (T : Finset (Fin (n+1))) (p q : Fin (n+1)) : Prop :=
  p ∈ T ∧ q ∈ T ∧ p < q ∧ ∀ r ∈ T, r ≤ p ∨ q ≤ r

/-- The endpoints are max T and the reflected min T. Neither is
treated as an interior edge of doubled size. -/
def MenuTest (b t w : ℝ) (T : Finset (Fin (n+1))) : Prop :=
  (∃ p, IsGreatest (T : Set (Fin (n+1))) p ∧ EndTest n b t w p.val) ∨
  (∃ q, IsLeast (T : Set (Fin (n+1))) q ∧ EndTest n b t w (n-q.val)) ∨
  (∃ p q, Adjacent T p q ∧ GapTest n b t w p.val q.val)

theorem highTail_endTest (ht : 1 ≤ t) (hb : 0 ≤ b) (hw : 0 < w)
    (hx : Monotone x) (hs : ∑ i, |x i| ^ t ≤ 1)
    (h : w^t ≤ highTail b t x p) : EndTest n b t w p := by
  have ht' : 0 < t := by linarith
  rw [highTail_energy hb ht'] at h
  obtain ⟨u,hu,k,hk,_,hc⟩ := signCost_of_tail hb ht hw (positiveMass_anti ht'.le hx)
    (positiveMass_nonneg t x) h
  have hn := Finset.sum_nonneg (s := Finset.univ) fun i _ => negativeMass_nonneg t x i
  exact ⟨u,hu,by omega,hc.trans ((le_add_of_nonneg_right hn).trans
    ((split_mass ht' x).trans_le hs))⟩

theorem lowTail_endTest (ht : 1 ≤ t) (hb : 0 ≤ b) (hw : 0 < w)
    (hx : Monotone x) (hs : ∑ i, |x i| ^ t ≤ 1)
    (h : w^t ≤ lowTail b t x q) : EndTest n b t w q := by
  have ht' : 0 < t := by linarith
  rw [lowTail_energy hb ht'] at h
  obtain ⟨v,hv,k,hk,_,hc⟩ := signCost_of_tail hb ht hw (negativeMass_anti ht'.le hx)
    (negativeMass_nonneg t x) h
  have hp := Finset.sum_nonneg (s := Finset.univ) fun i _ => positiveMass_nonneg t x i
  exact ⟨v,hv,by omega,hc.trans ((le_add_of_nonneg_left hp).trans
    ((split_mass ht' x).trans_le hs))⟩

/-- The support witnesses supplied by flattening have opposite strict
signs and cannot use the same spectral slot. -/
theorem two_tails_gapTest (ht : 1 ≤ t) (hb : 0 ≤ b) (hw : 0 < w)
    (hx : Monotone x) (hs : ∑ i, |x i| ^ t ≤ 1)
    (hp : w^t ≤ highTail b t x p) (hq : w^t ≤ lowTail b t x (n-q)) :
    GapTest n b t w p q := by
  have ht' : 0 < t := by linarith
  rw [highTail_energy hb ht'] at hp
  rw [lowTail_energy hb ht'] at hq
  obtain ⟨u,hu,i,hi,hi',h₁⟩ := signCost_of_tail hb ht hw (positiveMass_anti ht'.le hx)
    (positiveMass_nonneg t x) hp
  obtain ⟨v,hv,j,hj,hj',h₂⟩ := signCost_of_tail hb ht hw (negativeMass_anti ht'.le hx)
    (negativeMass_nonneg t x) hq
  have hsep : j.val < i.rev.val :=
    Fin.mk_lt_mk.mp (lt_of_not_ge fun h => (positive_at_slot ht' hi').not_ge
      ((hx h).trans (negative_at_slot ht' hj').le))
  rw [Fin.val_rev] at hsep
  exact ⟨u,v,hu,hv,by omega,(add_le_add h₁ h₂).trans ((split_mass ht' x).trans_le hs)⟩

/-- A finite covered chain changes its label across one of its gaps,
unless an extreme member already has the required label. -/
theorem extreme_or_adjacent {T : Finset (Fin (n+1))} (hne : T.Nonempty)
    (A B : Fin (n+1) → Prop) (h : ∀ p ∈ T, A p ∨ B p)
    (hsep : ∀ p ∈ T, ∀ q ∈ T, A p → B q → p < q) :
    (∃ p, IsGreatest (T : Set _) p ∧ A p) ∨
    (∃ q, IsLeast (T : Set _) q ∧ B q) ∨ (∃ p q, Adjacent T p q ∧ A p ∧ B q) := by
  classical
  by_cases hA : (T.filter A).Nonempty
  · by_cases hB : (T.filter B).Nonempty
    · let p := (T.filter A).max' hA
      let q := (T.filter B).min' hB
      obtain ⟨hp,hp'⟩ := Finset.mem_filter.mp (Finset.max'_mem (T.filter A) hA)
      obtain ⟨hq,hq'⟩ := Finset.mem_filter.mp (Finset.min'_mem (T.filter B) hB)
      refine Or.inr (Or.inr ⟨p,q,⟨hp,hq,hsep p hp q hq hp' hq',?_⟩,hp',hq'⟩)
      intro r hr
      rcases h r hr with h₁|h₂
      · exact Or.inl (Finset.le_max' (T.filter A) r (Finset.mem_filter.mpr ⟨hr,h₁⟩))
      · exact Or.inr (Finset.min'_le (T.filter B) r (Finset.mem_filter.mpr ⟨hr,h₂⟩))
    · have hp := T.max'_mem hne
      exact Or.inl ⟨_,⟨hp,fun r hr => T.le_max' r hr⟩,(h _ hp).resolve_right
        fun hb => hB ⟨_,Finset.mem_filter.mpr ⟨hp,hb⟩⟩⟩
  · have hq := T.min'_mem hne
    exact Or.inr (Or.inl ⟨_,⟨hq,fun r hr => T.min'_le r hr⟩,(h _ hq).resolve_left
      fun ha => hA ⟨_,Finset.mem_filter.mpr ⟨hq,ha⟩⟩⟩)

theorem test_necessary (ht : 1 ≤ t) (hb : 0 ≤ b) (hw : 0 < w)
    {T : Finset (Fin (n+1))} (hne : T.Nonempty)
    {Y : HermitianMat 𝕜 n} (hY : MatrixPolynomial.schattenNorm t Y ≤ 1)
    (herr : ∀ p ∈ T, w ≤ strategyErr (normCut ht b) p (schattenEquiv 𝕜 n ht Y)) :
    MenuTest b t w T := by
  have ht' : 0 < t := by linarith
  have hs := (mass_le_one_iff ht' Y).mpr hY
  let A := fun p : Fin (n+1) => w^t ≤ highTail b t Y.sortedEig p.val
  let B := fun p : Fin (n+1) => w^t ≤ lowTail b t Y.sortedEig (n-p.val)
  have h (p) (hp : p ∈ T) : A p ∨ B p := by
    have hh := Real.rpow_le_rpow hw.le (herr p hp) ht'.le
    rw [strategyErr_normCut_eq_tails ht hb] at hh
    rcases highTail_or_lowTail_zero ht hb p Y.sortedEig_monotone with he|he
    · rw [he,zero_add] at hh
      exact Or.inr hh
    · rw [he,add_zero] at hh
      exact Or.inl hh
  have sep (p) (_ : p ∈ T) (q) (_ : q ∈ T) (hp : A p) (hq : B q) : p < q := by
    obtain ⟨u,v,hu,hv,hsum,_⟩ := two_tails_gapTest (p := p.val) (q := q.val)
      ht hb hw Y.sortedEig_monotone hs hp hq
    omega
  rcases extreme_or_adjacent hne A B h sep with ⟨p,hp,ha⟩|⟨q,hq,hb'⟩|⟨p,q,hpq,ha,hb'⟩
  · exact Or.inl ⟨p,hp,highTail_endTest ht hb hw Y.sortedEig_monotone hs ha⟩
  · exact Or.inr (Or.inl ⟨q,hq,lowTail_endTest ht hb hw Y.sortedEig_monotone hs hb'⟩)
  · exact Or.inr (Or.inr ⟨p,q,hpq,two_tails_gapTest ht hb hw Y.sortedEig_monotone hs ha hb'⟩)

end StructureCompetition.CubicMenus
