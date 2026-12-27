module

public import NonrationalStatementCore
public import StructureCompetition.MenuError

/-!
# Exact menu errors on binary incidence vectors

The sup distance between two distinct binary vectors is one. Thus even when there
are infinitely many possible strategies, a budget has zero optimal error exactly
when a finite menu within budget covers the tests. Otherwise its error is one.
The cover and obstruction bounds use the Chapter 7 menu-error lemmas.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen.Menu

open StructureCompetition


def binary (n : ℕ) : Set (Profile n) :=
  Set.range (fun s : Fin n → Bool ↦ fun i ↦ if s i then (1 : ℝ) else 0)

lemma finite_binary (n : ℕ) : (binary n).Finite := Set.finite_range _

abbrev X := Profile 14
abbrev B := binary 14

lemma finite_B : B.Finite := finite_binary 14

variable {n : ℕ}

private lemma bit {x : Profile n} (hx : x ∈ binary n) (i : Fin n) : x i = 0 ∨ x i = 1 := by
  obtain ⟨s, rfl⟩ := hx
  cases h : s i <;> simp [h]

lemma dist_le_one {x y : Profile n} (hx : x ∈ binary n) (hy : y ∈ binary n) : dist x y ≤ 1 := by
  refine (dist_pi_le_iff zero_le_one).mpr (fun i ↦ ?_)
  rcases bit hx i with h | h <;> rcases bit hy i with g | g <;> simp [Real.dist_eq, h, g]

lemma one_le_dist {x y : Profile n} (hx : x ∈ binary n) (hy : y ∈ binary n) (hne : x ≠ y) :
    1 ≤ dist x y := by
  by_contra! hlt
  apply hne
  funext i
  have hd := (dist_le_pi_dist x y i).trans_lt hlt
  rcases bit hx i with h | h <;> rcases bit hy i with g | g <;> simp [Real.dist_eq, h, g] at hd ⊢

variable {ι : Type*} {S : ι → Set (Profile n)} {K : Set (Profile n)} {j : ℕ}

/-- A cover by a nonempty menu of at most `j` strategies. -/
def Covers (S : ι → Set (Profile n)) (K : Set (Profile n)) (j : ℕ) : Prop :=
  ∃ T : Finset ι, T.Nonempty ∧ T.card ≤ j ∧ ∀ x ∈ K, ∃ h ∈ T, x ∈ S h

private lemma cover_bound (hk : K.Nonempty) (hc : IsCompact K) (h : Covers S K j) :
    W S K j ≤ 0 := by
  obtain ⟨T, ht, hcard, hcov⟩ := h
  refine (W_le_menuErr S hc hk T ht hcard).trans ((menuErr_le_iff S hk T ht 0 hc).mpr ?_)
  intro x hx
  obtain ⟨a, ha, hxa⟩ := hcov x hx
  refine (Finset.inf'_le (f := fun b ↦ strategyErr S b x) ha).trans ?_
  rw [strategyErr_eq_infDist_S, Metric.infDist_zero_of_mem hxa]

private lemma missed_bound [Nonempty ι] (hs : ∀ h, (S h).Nonempty)
    (hb : ∀ h, S h ⊆ binary n) (hkb : K ⊆ binary n) (hj : 1 ≤ j) (hn : ¬ Covers S K j) :
    1 ≤ W S K j := by
  have hc := ((finite_binary n).subset hkb).isCompact
  refine le_csInf (W_set_nonempty S K hj) ?_
  rintro _ ⟨T, ht, hcard, rfl⟩
  have hmiss : ¬ ∀ x ∈ K, ∃ a ∈ T, x ∈ S a := fun h ↦ hn ⟨T, ht, hcard, h⟩
  push Not at hmiss
  obtain ⟨x, hx, hnone⟩ := hmiss
  refine le_trans ?_ (menuPointErr_le_menuErr S hc T ht hx)
  refine Finset.le_inf' ht _ (fun a ha ↦ ?_)
  rw [strategyErr_eq_infDist_S]
  exact (Metric.le_infDist (hs a)).mpr (fun y hy ↦
    one_le_dist (hkb hx) (hb a hy) (fun e ↦ hnone a ha (e.symm ▸ hy)))

private lemma unit_bound [Nonempty ι] (hs : ∀ h, (S h).Nonempty)
    (hb : ∀ h, S h ⊆ binary n) (hk : K.Nonempty) (hkb : K ⊆ binary n) (hj : 1 ≤ j) :
    W S K j ≤ 1 := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  obtain ⟨y, hy⟩ := hs a
  have hc := ((finite_binary n).subset hkb).isCompact
  have ht := Finset.singleton_nonempty a
  refine (W_le_menuErr S hc hk {a} ht (by simpa using hj)).trans
    ((menuErr_le_iff S hk {a} ht 1 hc).mpr ?_)
  intro x hx
  simp only [menuPointErr, Finset.inf'_singleton, strategyErr_eq_infDist_S]
  exact (Metric.infDist_le_dist_of_mem hy).trans (dist_le_one (hkb hx) (hb a hy))

/-- The binary case admits no intermediate value and no unattained zero error.
The strategy index need not be finite. -/
theorem dichotomy [Nonempty ι] (hs : ∀ h, (S h).Nonempty) (hb : ∀ h, S h ⊆ binary n)
    (hk : K.Nonempty) (hkb : K ⊆ binary n) (hj : 1 ≤ j) :
    (W S K j = 0 ↔ Covers S K j) ∧ (W S K j = 1 ↔ ¬ Covers S K j) := by
  have hc := ((finite_binary n).subset hkb).isCompact
  by_cases h : Covers S K j
  · have hz : W S K j = 0 := (cover_bound hk hc h).antisymm
      ((W_inf_nonneg S hc hk).trans (W_inf_le_W S hc hk hs hj))
    simp [h, hz]
  · have ho := (unit_bound hs hb hk hkb hj).antisymm (missed_bound hs hb hkb hj h)
    simp [h, ho]

private lemma adaptive_of_zero [Nonempty ι] (hs : ∀ h, (S h).Nonempty)
    (hk : K.Nonempty) (hkb : K ⊆ binary n) (hj : 1 ≤ j) (hw : W S K j = 0) :
    W_inf S K = 0 := by
  have hc := ((finite_binary n).subset hkb).isCompact
  exact ((W_inf_le_W S hc hk hs hj).trans_eq hw).antisymm (W_inf_nonneg S hc hk)

lemma covers_one_iff : Covers S K 1 ↔ ∃ h, K ⊆ S h := by
  constructor
  · rintro ⟨T, ht, hcard, hm⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hcard.antisymm (Finset.card_pos.mpr ht))
    exact ⟨a, fun x hx ↦ by simpa using hm x hx⟩
  · rintro ⟨a, ha⟩
    exact ⟨{a}, Finset.singleton_nonempty _, by simp, fun _ hx ↦ ⟨a, by simp, ha hx⟩⟩

theorem no_single [Nonempty ι] (hs : ∀ h, (S h).Nonempty) (hb : ∀ h, S h ⊆ binary n)
    (hk : K.Nonempty) (hkb : K ⊆ binary n) (hn : ∀ h, ¬ K ⊆ S h) : W S K 1 = 1 := by
  apply (dichotomy hs hb hk hkb le_rfl).2.mpr
  rintro hc
  obtain ⟨a, ha⟩ := covers_one_iff.mp hc
  exact hn a ha

theorem pair (hs : ∀ h, (S h).Nonempty) (hb : ∀ h, S h ⊆ binary n)
    (hk : K.Nonempty) (hkb : K ⊆ binary n) (hp : ∃ h g, K ⊆ S h ∪ S g) :
    W S K 2 = 0 ∧ W_inf S K = 0 := by
  classical
  obtain ⟨a, b, hab⟩ := hp
  let _ : Nonempty ι := ⟨a⟩
  have hc : Covers S K 2 := by
    refine ⟨{a, b}, ⟨a, by simp⟩, (Finset.card_insert_le _ _).trans (by simp), fun x hx ↦ ?_⟩
    rcases hab hx with ha | hb
    · exact ⟨a, by simp, ha⟩
    · exact ⟨b, by simp, hb⟩
  have hw := (dichotomy hs hb hk hkb (by decide : 1 ≤ (2 : ℕ))).1.mpr hc
  exact ⟨hw, adaptive_of_zero hs hk hkb (by decide) hw⟩

theorem split (hs : ∀ h, (S h).Nonempty) (hb : ∀ h, S h ⊆ binary n)
    (hk : K.Nonempty) (hkb : K ⊆ binary n) (hn : ∀ h, ¬ K ⊆ S h)
    (hp : ∃ h g, K ⊆ S h ∪ S g) :
    W S K 1 = 1 ∧ W S K 2 = 0 ∧ W_inf S K = 0 ∧ Gamma S K = 1 := by
  let _ : Nonempty ι := ⟨hp.choose⟩
  have h₁ := no_single hs hb hk hkb hn
  obtain ⟨h₂, had⟩ := pair hs hb hk hkb hp
  exact ⟨h₁, h₂, had, by rw [Gamma, E_fixed, h₁, had, sub_zero]⟩

theorem single (hs : ∀ h, (S h).Nonempty) (hb : ∀ h, S h ⊆ binary n)
    (hk : K.Nonempty) (hkb : K ⊆ binary n) (hc : ∃ h, K ⊆ S h) :
    W S K 1 = 0 ∧ W_inf S K = 0 ∧ Gamma S K = 0 := by
  let _ : Nonempty ι := ⟨hc.choose⟩
  have h₁ := (dichotomy hs hb hk hkb le_rfl).1.mpr (covers_one_iff.mpr hc)
  have had := adaptive_of_zero hs hk hkb le_rfl h₁
  exact ⟨h₁, had, by rw [Gamma, E_fixed, h₁, had, sub_zero]⟩

end Fourteen.Menu
