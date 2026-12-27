module

public import FixedXC.Spatial
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Finset.Sort

/-! Splitting a nonnegative test into tests vanishing at the two chosen
endpoints. A separating form supplies the perturbation direction whenever
the zero rows and the left endpoint span a proper subspace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Spatial

open Module

variable {n r : ℕ}

abbrev TestForm (r : ℕ) := Row r →ₗ[ℝ] ℝ

def positiveRows (P : Fin n → Row r) (f : TestForm r) :=
  Finset.univ.filter (fun i => 0 < f (P i))

def pinnedRows (P : Fin n → Row r) (l : Fin n) (f : TestForm r) :=
  Finset.univ.filter (fun i => i = l ∨ f (P i) = 0)

def pinnedSpan (P : Fin n → Row r) (l : Fin n) (f : TestForm r) :=
  Submodule.span ℝ (P '' (pinnedRows P l f : Set (Fin n)))

variable {P : Fin n → Row r} {l u : Fin n} {f g : TestForm r}

/-- The direction itself need only be positive somewhere. Its negative
values cause no difficulty when moving to the first new zero. -/
theorem slide (hf : ∀ i, 0 ≤ f (P i)) (hg : ∃ i, 0 < g (P i))
    (hz : ∀ i, f (P i) = 0 → g (P i) = 0) :
    ∃ a : ℝ, 0 < a ∧ (∀ i, 0 ≤ (f - a • g) (P i)) ∧
      (positiveRows P (f - a • g)).card < (positiveRows P f).card := by
  obtain ⟨j,hj⟩ := hg
  have hne : (positiveRows P g).Nonempty :=
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  obtain ⟨i,hi,hmin⟩ := (positiveRows P g).exists_min_image (fun i => f (P i)/g (P i)) hne
  have hgi : 0 < g (P i) := (Finset.mem_filter.mp hi).2
  have hfi := (hf i).lt_of_ne (fun h => hgi.ne' (hz _ h.symm))
  let a := f (P i) / g (P i)
  have ha : 0 < a := div_pos hfi hgi
  refine ⟨a,ha,fun k => ?_,Finset.card_lt_card ⟨?_,?_⟩⟩
  · change 0 ≤ f (P k) - a*g (P k)
    apply sub_nonneg.mpr
    rcases le_or_gt (g (P k)) 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos ha.le h).trans (hf _)
    · exact (le_div_iff₀ h).mp (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  · intro k hk
    have h : 0 < f (P k) - a*g (P k) := (Finset.mem_filter.mp hk).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hf k).lt_of_ne ?_⟩
    intro h'
    rw [hz k h'.symm,← h',mul_zero,sub_zero] at h
    exact (lt_irrefl _ h)
  · intro hin
    have h : 0 < f (P i) - (f (P i)/g (P i))*g (P i) :=
      (Finset.mem_filter.mp (hin (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hfi⟩))).2
    rw [div_mul_cancel₀ _ hgi.ne',sub_self] at h
    exact lt_irrefl _ h

private theorem direction (ht : Submodule.span ℝ (Set.range P) = ⊤)
    (hf : ∀ i, 0 ≤ f (P i)) (hl : 0 < f (P l))
    (hs : pinnedSpan P l f ≠ ⊤) :
    ∃ b : TestForm r, (∃ i, 0 < b (P i)) ∧ (∃ i, 0 < (-b) (P i)) ∧
      ∀ i, f (P i) = 0 → b (P i) = 0 := by
  obtain ⟨g,hg,hsub⟩ := (pinnedSpan P l f).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hs)
  have van (i) (hi : i = l ∨ f (P i) = 0) : g (P i) = 0 :=
    hsub (Submodule.subset_span ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)
  have some : ∃ i, g (P i) ≠ 0 := by
    by_contra! h
    have hk : Submodule.span ℝ (Set.range P) ≤ LinearMap.ker g := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact h i
    rw [ht,top_le_iff,LinearMap.ker_eq_top] at hk
    exact hg hk
  obtain ⟨i,hi⟩ := some
  have hfi := (hf i).lt_of_ne (fun h => hi (van i (Or.inr h.symm)))
  obtain ⟨a,ha,hv⟩ : ∃ a : TestForm r, 0 < a (P i) ∧
      ∀ j, j = l ∨ f (P j) = 0 → a (P j) = 0 := by
    rcases lt_or_gt_of_ne hi with h | h
    · exact ⟨-g,neg_pos.mpr h,fun j h => by simp [van j h]⟩
    · exact ⟨g,h,van⟩
  let c := a (P i) / f (P i) / 2
  have hc : 0 < c := half_pos (div_pos ha hfi)
  refine ⟨a - c • f,⟨i,?_⟩,⟨l,?_⟩,fun j hj => ?_⟩
  · change 0 < a (P i) - c * f (P i)
    have he : c * f (P i) = a (P i) / 2 := by
      unfold c
      field_simp
    rw [he]
    linarith
  · change 0 < -(a (P l) - c * f (P l))
    rw [hv l (Or.inl rfl),zero_sub,neg_neg]
    exact mul_pos hc hl
  · change a (P j) - c * f (P j) = 0
    rw [hv j (Or.inr hj),hj,mul_zero,sub_zero]

/-- Every test splits provided no positive-at-both-ends test has a
zero set that spans the whole row space after adjoining the left end. -/
theorem split_of_pinned (ht : Submodule.span ℝ (Set.range P) = ⊤)
    (hpin : ∀ a : TestForm r, (∀ i, 0 ≤ a (P i)) → 0 < a (P l) →
      0 < a (P u) → pinnedSpan P l a ≠ ⊤)
    (f : TestForm r) (hf : ∀ i, 0 ≤ f (P i)) :
    ∃ g h : TestForm r, g (P l) = 0 ∧ h (P u) = 0 ∧
      (∀ i, 0 ≤ g (P i)) ∧ (∀ i, 0 ≤ h (P i)) ∧ f = g + h := by
  generalize hk : (positiveRows P f).card = k
  induction k using Nat.strong_induction_on generalizing f with
  | ind k ih =>
    by_cases zl : f (P l) = 0
    · exact ⟨f,0,zl,rfl,hf,fun _ => le_rfl,(add_zero _).symm⟩
    by_cases zu : f (P u) = 0
    · exact ⟨0,f,rfl,zu,fun _ => le_rfl,hf,(zero_add _).symm⟩
    have hl := (hf l).lt_of_ne (Ne.symm zl)
    have hu := (hf u).lt_of_ne (Ne.symm zu)
    obtain ⟨v,hv,hw,hz⟩ := direction ht hf hl (hpin f hf hl hu)
    obtain ⟨a,ha,fa,na⟩ := slide hf hv hz
    obtain ⟨b,hb,fb,nb⟩ := slide hf hw (fun i hi => by simp [hz i hi])
    obtain ⟨g₁,h₁,gl₁,hu₁,ng₁,nh₁,eq₁⟩ := ih _ (na.trans_eq hk) _ fa rfl
    obtain ⟨g₂,h₂,gl₂,hu₂,ng₂,nh₂,eq₂⟩ := ih _ (nb.trans_eq hk) _ fb rfl
    let c := b / (a+b)
    let d := a / (a+b)
    have hp := add_pos ha hb
    have hc := (div_pos hb hp).le
    have hd := (div_pos ha hp).le
    refine ⟨c • g₁ + d • g₂, c • h₁ + d • h₂,?_,?_,fun i => ?_,fun i => ?_,?_⟩
    · simp [gl₁,gl₂]
    · simp [hu₁,hu₂]
    · exact add_nonneg (mul_nonneg hc (ng₁ i)) (mul_nonneg hd (ng₂ i))
    · exact add_nonneg (mul_nonneg hc (nh₁ i)) (mul_nonneg hd (nh₂ i))
    · rw [add_add_add_comm, ← smul_add, ← smul_add, ← eq₁, ← eq₂]
      apply LinearMap.ext
      intro x
      simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
        LinearMap.neg_apply,smul_eq_mul,c,d]
      field_simp
      ring

end FixedXC.Spatial
