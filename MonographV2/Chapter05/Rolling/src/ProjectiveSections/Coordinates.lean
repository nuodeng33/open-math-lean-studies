module

public import ProjectiveSections.Reduction

@[expose] public section
namespace MultiplicationBudget.ProjectiveSections
open CutRanks Variations Specialization Submodule
noncomputable section

open IsLocalRing

variable {K σ : Type} [Field K] [CharZero K] {O B : ValuationSubring K}
  {S : Directions K} {t z : K} {v : σ → K}

abbrev forms (O : ValuationSubring K) (S : Directions K) (v : σ → K) :=
  span (baseRing O S) (Set.range v)

lemma point_of_ratios (e : Above O S B) (mem : t ∈ forms O S v) (nz : t ≠ 0)
    (into : ∀ i, v i/t ∈ B) :
    Point (forms O S v) (nullIdeal O S) B t := by
  refine ⟨e,mem,nz,?_⟩
  intro a ha
  induction ha using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    exact into i
  | zero => rw [zero_div];exact B.zero_mem
  | add a b _ _ ia ib => rw [add_div];exact B.toSubring.add_mem ia ib
  | smul a b _ ib =>
    change (a:K)*b/t ∈ B
    rw [mul_div_assoc]
    exact B.toSubring.mul_mem (e.base a.property) ib

variable [CharZero (ResidueField B)]

lemma compare_ratios (q : Point (forms O S v) (nullIdeal O S) B z)
    (p : Point (forms O S v) (nullIdeal O S) B t)
    {d : Diff (ResidueField B)} (hd : d ∈ relative p.above)
    (kill : ∀ i, d (red B (v i/t) (p.into _ (subset_span (Set.mem_range_self i)))) = 0)
    {a : K} (ha : a ∈ forms O S v) :
    d (red B (a/z) (q.into _ ha)) = 0 := by
  have zn := q.nz
  have tn := p.nz
  have hz : red B (z/t) (p.into z q.member) ≠ 0 := by
    rw [Ne,red_zero]
    intro bad
    have h := small_mul (q.into t p.member) bad
    rw [show t/z*(z/t) = 1 by field_simp] at h
    exact unit_survives _ h
  have eq := red_product (p.into a ha) (q.into _ ha) (p.into z q.member)
    (show a/t = (a/z)*(z/t) by field_simp)
  have ha' := red_span v p hd kill ha
  rw [eq,d.leibniz,red_span v p hd kill q.member,smul_zero,zero_add] at ha'
  exact (smul_eq_zero.mp ha').resolve_left hz

end
end MultiplicationBudget.ProjectiveSections
