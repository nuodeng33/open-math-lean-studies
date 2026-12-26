import PairRows.Main
import Mathlib.Algebra.Polynomial.Roots

/-! A real polynomial sign test needs one sample at every cut and one
inside each complementary interval. The two unbounded intervals are
sampled by unit translations, and no non-vanishing pivot is assumed. -/
namespace MultiplicationBudget.PairDecision
open Polynomial Set
noncomputable section

def samples (s : Finset ℝ) : Finset ℝ :=
  insert 0 (s ∪ (s.image fun t => t-1) ∪ (s.image fun t => t+1) ∪
    ((s ×ˢ s).image fun t => (t.1+t.2)/2))

def SameCut (s : Finset ℝ) (x y : ℝ) :=
  x = y ∨ ∀ a ∈ s, (a < x ∧ a < y) ∨ (x < a ∧ y < a)

variable {s t : Finset ℝ} {x y : ℝ}

lemma SameCut.swap (h : SameCut s x y) : SameCut s y x := by
  rcases h with h|h
  · exact Or.inl h.symm
  exact Or.inr fun a ha => (h a ha).imp And.symm And.symm

lemma SameCut.restrict (h : SameCut s x y) (ht : t ⊆ s) : SameCut t x y :=
  h.imp_right fun h a ha => h a (ht ha)

theorem exists_sample (s : Finset ℝ) (x : ℝ) :
    ∃ y ∈ samples s, SameCut s x y := by
  by_cases h : x ∈ s
  · exact ⟨x,by simp [samples,h],Or.inl rfl⟩
  let L := s.filter fun t => t < x
  let R := s.filter fun t => x < t
  have split (a : ℝ) (ha : a ∈ s) : a ∈ L ∨ a ∈ R := by
    have hn : a ≠ x := fun e => h (e ▸ ha)
    exact (lt_or_gt_of_ne hn).imp (fun ht => Finset.mem_filter.mpr ⟨ha,ht⟩)
      (fun ht => Finset.mem_filter.mpr ⟨ha,ht⟩)
  by_cases hl : L.Nonempty
  · let a := L.max' hl
    obtain ⟨ha,hax⟩ := Finset.mem_filter.mp (L.max'_mem hl)
    have hu (t : ℝ) (ht : t ∈ L) : t ≤ a := Finset.le_max' _ _ ht
    by_cases hr : R.Nonempty
    · let b := R.min' hr
      obtain ⟨hb,hxb⟩ := Finset.mem_filter.mp (R.min'_mem hr)
      have hab : a < b := hax.trans hxb
      refine ⟨(a+b)/2,?_,Or.inr ?_⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩))
      intro t ht
      rcases split t ht with hL|hR
      · exact Or.inl ⟨(Finset.mem_filter.mp hL).2,by linarith only [hu t hL,hab]⟩
      have hu' : b ≤ t := Finset.min'_le _ _ hR
      exact Or.inr ⟨(Finset.mem_filter.mp hR).2,by linarith only [hu',hab]⟩
    refine ⟨a+1,?_,Or.inr ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,ha,rfl⟩)))
    intro t ht
    have hL := (split t ht).resolve_right fun ht' => hr ⟨t,ht'⟩
    exact Or.inl ⟨(Finset.mem_filter.mp hL).2,by linarith only [hu t hL]⟩
  by_cases hr : R.Nonempty
  · let b := R.min' hr
    have hb : b ∈ s := (Finset.mem_filter.mp (R.min'_mem hr)).1
    refine ⟨b-1,?_,Or.inr ?_⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b,hb,rfl⟩))))
    intro t ht
    have hR := (split t ht).resolve_left fun ht' => hl ⟨t,ht'⟩
    have hu : b ≤ t := Finset.min'_le _ _ hR
    exact Or.inr ⟨(Finset.mem_filter.mp hR).2,by linarith only [hu]⟩
  refine ⟨0,Finset.mem_insert_self _ _,Or.inr ?_⟩
  intro t ht
  exact False.elim ((split t ht).elim (fun hL => hl ⟨t,hL⟩) (fun hR => hr ⟨t,hR⟩))

lemma SameCut.no_root (p : ℝ[X]) (hp : p ≠ 0) (h : SameCut p.roots.toFinset x y)
    (hne : x ≠ y) {t : ℝ} (ht : t ∈ Icc x y) : p.eval t ≠ 0 := by
  intro he
  have hh : t ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he)
  rcases h.resolve_left hne t hh with ⟨h₁,_⟩|⟨_,h₂⟩
  · exact h₁.not_ge ht.1
  exact h₂.not_ge ht.2

lemma SameCut.neg (p : ℝ[X]) (h : SameCut p.roots.toFinset x y)
    (hx : p.eval x < 0) : p.eval y < 0 := by
  have hp : p ≠ 0 := by intro he;simp [he] at hx
  by_contra! hy
  have hn : x ≠ y := by rintro rfl; exact hx.not_ge hy
  rcases le_total x y with hl|hl
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc hl p.continuous.continuousOn
      (show (0:ℝ) ∈ Icc (p.eval x) (p.eval y) from ⟨hx.le,hy⟩)
    exact h.no_root p hp hn ht he
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hl p.continuous.continuousOn
    (show (0:ℝ) ∈ Icc (p.eval x) (p.eval y) from ⟨hx.le,hy⟩)
  exact h.swap.no_root p hp hn.symm ht he

def Cuts (P : ℝ → Prop) := ∃ s : Finset ℝ, ∀ x y, SameCut s x y → (P x ↔ P y)

theorem Cuts.sampling {P : ℝ → Prop} (h : Cuts P) :
    ∃ s : Finset ℝ, (∀ x y, SameCut s x y → (P x ↔ P y)) ∧
      ((∃ x, P x) ↔ ∃ y ∈ samples s, P y) := by
  obtain ⟨s,h⟩ := h
  refine ⟨s,h,?_,?_⟩
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy,hs⟩ := exists_sample s x
    exact ⟨y,hy,(h x y hs).mp hx⟩
  rintro ⟨y,_,hy⟩
  exact ⟨y,hy⟩

#print axioms samples
#print axioms SameCut
#print axioms SameCut.swap
#print axioms SameCut.restrict
#print axioms exists_sample
#print axioms SameCut.no_root
#print axioms SameCut.neg
#print axioms Cuts
#print axioms Cuts.sampling
end
end MultiplicationBudget.PairDecision
