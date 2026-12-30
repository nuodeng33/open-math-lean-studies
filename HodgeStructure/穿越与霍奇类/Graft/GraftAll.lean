import GraftMargin

namespace EdgeAssembly
open Metric StructureCompetition SharedLift Finset
open scoped RealInnerProductSpace
noncomputable section
universe u v
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T : Type*} [Fintype T]
variable {ι P : Type*} {D : Family ι P E} {A B : Finset P} {k : ℕ} {δ r : ℝ}

def allPositive (D : Family ι P E) (A B : Finset P) (k : ℕ) (δ r : ℝ) : Prop :=
  ∀ R : Finset P, R.card ≤ k → ∀ g : P → E,
    (∀ p ∈ B, dist (D.obs p) (g p) ≤ δ) →
    ∀ (C : Type v) [Fintype C] (q : C → E), remaining A B R g ⊆ Set.range q →
      ∀ x : E, ‖x‖ ≤ r → inside q x

theorem stronger {t : ℝ} (h : Robust D A B k δ t) (hr : r < t) :
    allPositive D A B k δ r := by
  intro R hR g hg C _ q hq x hx
  exact largerBall (Set.Subset.trans (h R hR g hg) (convexHull_mono hq))
    (hx.trans_lt hr)

theorem displaced (h : allPositive D A B k δ r)
    (hr : 0 ≤ r) (hd : 0 ≤ δ) {x : E} (hx : x ∈ sphere (0:E) 1)
    {C : Type v} [Fintype C] (q : C → E) (hq : remaining A B ∅ D.obs ⊆ Set.range q) :
    inside q ((r+δ) • x) := by
  let g (p : P) := D.obs p - δ • x
  let f (i : C) := q i - δ • x
  have hw : ∀ p ∈ B, dist (D.obs p) (g p) ≤ δ := by
    intro p _
    rw [dist_eq_norm,show D.obs p - g p = δ • x by unfold g; abel,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg hd,mem_sphere_zero_iff_norm.mp hx,mul_one]
  have ht : remaining A B ∅ g ⊆ Set.range f := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨i,hi⟩ := hq (show D.obs p ∈ remaining A B ∅ D.obs from ⟨p,hp,rfl⟩)
    exact ⟨i,by simp [f,g,hi]⟩
  have he : ‖r • x‖ ≤ r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,mem_sphere_zero_iff_norm.mp hx,mul_one]
  obtain ⟨w,hp,h1,ha⟩ := h ∅ (by simp) g hw C f ht _ he
  refine ⟨w,hp,h1,?_⟩
  simp only [f,smul_sub,sum_sub_distrib,← sum_smul,h1,one_smul] at ha
  rw [add_smul,← ha,sub_add_cancel]

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem room (h : allPositive D A B k δ r) (hr : 0 ≤ r) (hd : 0 ≤ δ)
    (hp : 0 < r+δ) :
    ∃ t : ℝ, r+δ < t ∧ Robust D A B 0 0 t := by
  let Y := remaining A B ∅ D.obs
  have hy : Y.Finite := remainFinite A B ∅ D.obs
  let : Fintype Y := hy.fintype
  let q : Y → E := Subtype.val
  have hq : Y ⊆ Set.range q := fun y hh => ⟨⟨y,hh⟩,rfl⟩
  have hdir : ∀ x ∈ sphere (0:E) 1, ∃ i, r+δ < ⟪x,q i⟫ := by
    intro x hx
    apply strictDirection hx hp (displaced h hr hd hx q hq)
    have hn : -x ∈ sphere (0:E) 1 := mem_sphere_zero_iff_norm.mpr
      (by rw [norm_neg,mem_sphere_zero_iff_norm.mp hx])
    rw [neg_smul,←smul_neg]
    exact displaced h hr hd hn q hq
  obtain ⟨t,ht,hb⟩ := uniform hdir
  refine ⟨t,ht,?_⟩
  intro R hR g hg
  have he : R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hR)
  subst R
  apply hullFromTests (remainFinite _ _ _ _)
  intro x hx
  obtain ⟨i,hi⟩ := hb _ hx
  refine ⟨q i,?_,hi⟩
  obtain ⟨p,hp',hz⟩ := i.property
  exact ⟨p,hp',(dist_le_zero.mp (hg _ hp'.1)).symm.trans hz⟩

end
end EdgeAssembly
