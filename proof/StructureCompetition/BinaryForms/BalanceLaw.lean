module

public import StructureCompetition.BinaryForms.GridWeights

/-! Classification of every first-order balance in all degrees at least three, including nonoptimal ones. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {w : ℝ → ℝ}

def SingleAxis (d : ℕ) (P : ℝ[X]) :=
  ∃ s∈period, ∃ a : ℝ, |a|=1 ∧ P=a • axis d s

def DoubleAxis (d : ℕ) (P : ℝ[X]) :=
  ∃ s∈period, ∃ t∈period, cos (s-t)=0 ∧
    ∃ a b : ℝ, |a|=1 ∧ |b|=1 ∧ P=twoAxes d s t a b

def GridPoint (d : ℕ) (P : ℝ[X]) :=
  ∃ k : ℕ, ∃ e s a : ℝ, Admissible d k e ∧ |a|=1 ∧ P=a • regular d k e s

theorem Support.point (h : Support d P S w) (hc : 3≤S.card) (hn : Nonconstant d P) :
    ∃ e s a : ℝ, Admissible d S.card e ∧ s∈period ∧ |a|=1 ∧
      P=a • regular d S.card e s ∧ S=sites S.card s ∧
      (∀ x∈S, w x=((S.card:ℝ)*criticalValue d S.card e)⁻¹) ∧
      ratio d P^2=criticalValue d S.card e := by
  have hg := h.nonempty
  have hd := h.size hn
  obtain ⟨e,hp⟩ := h.lift.pattern (by omega) hc
  obtain ⟨he,hw⟩ := h.normal_form hc hn hp hg
  have ha := h.sign _ (S.min'_mem hg)
  have hm := h.admissible hc hn hp
  exact ⟨e,_,_,hm,h.location _ (S.min'_mem hg),ha,he,h.grid hc hn hp hg,hw,by
    conv_lhs => rw [he,ratio_scale _ _ ha.ne,regular_ratio hm]⟩

theorem Support.complete (h : Support d P S w) (hd : 3≤d) (hn : Nonconstant d P) :
    contacts d P=(S : Set ℝ) ∧ (∀ x∈S, ∀ y∈S, w x=w y) := by
  by_cases hc : 3≤S.card
  · obtain ⟨e,hp⟩ := h.lift.pattern (by omega) hc
    have hw := (h.normal_form hc hn hp h.nonempty).2
    exact ⟨h.grid_complete hc hn hp,fun x hx y hy => (hw _ hx).trans (hw _ hy).symm⟩
  obtain ⟨he,hw,_⟩ := h.small_all hd (by omega)
  exact ⟨he,fun x hx y hy => (hw _ hx).trans (hw _ hy).symm⟩

theorem Support.constant (h : Support d P S w) (hn : ¬Nonconstant d P) :
    RadialPoint d P := by
  obtain ⟨n,he⟩ := (Nat.even_or_odd d).resolve_right
    (fun ho => hn (odd_nonconstant h.form h.nonzero ho))
  rw [←two_mul] at he
  subst d
  have he := constant_even h.form hn
  have hu := h.unit
  rw [he,spectral_scale,radial_spectral,mul_one] at hu
  refine ⟨n,rfl,?_⟩
  rcases eq_or_eq_neg_of_abs_eq hu with h₁|h₁
  · exact .inl (by rwa [h₁,one_smul] at he)
  exact .inr (by rwa [h₁,neg_one_smul] at he)

theorem balance_iff (hd : 3≤d) :
    Balanced d P ↔ RadialPoint d P ∨ SingleAxis d P ∨ DoubleAxis d P ∨ GridPoint d P := by
  constructor
  · rintro ⟨S,w,h⟩
    by_cases hn : Nonconstant d P
    case neg => exact .inl (h.constant hn)
    right
    have hc := Finset.card_pos.mpr h.nonempty
    rcases (show S.card=1 ∨ S.card=2 ∨ 3≤S.card by omega) with hs|hs|hs
    · obtain ⟨s,rfl⟩ := Finset.card_eq_one.mp hs
      exact .inl ⟨s,h.location s (by simp),_,h.sign s (by simp),h.single.2⟩
    · obtain ⟨s,t,he,rfl⟩ := Finset.card_eq_two.mp hs
      obtain ⟨_,_,ho,hp⟩ := h.double he (by omega)
      exact .inr (.inl ⟨s,h.location s (by simp),t,h.location t (by simp),ho,
        _,_,h.sign s (by simp),h.sign t (by simp),hp⟩)
    obtain ⟨e,s,a,hm,_,ha,he,_⟩ := h.point hs hn
    exact .inr (.inr ⟨_,e,s,a,hm,ha,he⟩)
  rintro (⟨n,rfl,he⟩|⟨s,hs,a,ha,rfl⟩|⟨s,hs,t,ht,ho,a,b,ha,hb,rfl⟩|⟨k,e,s,a,hm,ha,rfl⟩)
  · have h := radial_support (Nat.lt_succ_self (2*n))
    rcases he with rfl|rfl
    · exact ⟨_,_,h⟩
    exact ⟨_,_,h.neg⟩
  · exact ⟨_,_,axis_support _ hs ha⟩
  · exact ⟨_,_,axes_support (by omega : 2≤d) hs ht ho ha hb⟩
  obtain ⟨S,w,h⟩ := regular_balanced hm s
  exact ⟨_,_,h.signed ha⟩

end
end StructureCompetition.BinaryForms
