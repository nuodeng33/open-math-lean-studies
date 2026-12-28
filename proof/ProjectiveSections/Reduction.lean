module

public import ProjectiveSections.Vary

@[expose] public section
namespace MultiplicationBudget.ProjectiveSections
open CutRanks Variations Specialization Submodule
noncomputable section

open IsLocalRing

variable {K : Type} [Field K] {B : ValuationSubring K} {x y u : K}

lemma red_add (hx : x ∈ B) (hy : y ∈ B) :
    red B (x+y) (B.toSubring.add_mem hx hy) = red B x hx + red B y hy :=
  map_add (residue B) (⟨x,hx⟩ : B) (⟨y,hy⟩ : B)

lemma red_mul (hx : x ∈ B) (hy : y ∈ B) :
    red B (x*y) (B.toSubring.mul_mem hx hy) = red B x hx * red B y hy :=
  map_mul (residue B) (⟨x,hx⟩ : B) (⟨y,hy⟩ : B)

lemma red_one (B : ValuationSubring K) : red B 1 B.one_mem = 1 := map_one (residue B)

lemma red_eq_of_eq (hx : x ∈ B) (hy : y ∈ B) (e : x = y) : red B x hx = red B y hy := by
  subst x
  rfl

lemma red_product (hx : x ∈ B) (hy : y ∈ B) (hu : u ∈ B) (eq : x = y*u) :
    red B x hx = red B y hy * red B u hu := by
  rw [←red_mul]
  exact red_eq_of_eq _ _ eq

lemma red_sum (hx : x ∈ B) (hy : y ∈ B) (hu : u ∈ B) (eq : x = y+u) :
    red B x hx = red B y hy + red B u hu := by
  rw [←red_add]
  exact red_eq_of_eq _ _ eq

variable [CharZero K] {O : ValuationSubring K} {S : Directions K}
  [CharZero (ResidueField B)] {e : Above O S B}

lemma red_fixed (hz : x ∈ O) (he : Fixed S x) (e : Above O S B) :
    Fixed (relative e) (red B x (e.into he hz)) :=
  fun _ hd => hd (⟨x,hz,he⟩ : baseRing O S)

lemma red_span {σ : Type} (v : σ → K) {t : K}
    (p : Point (span (baseRing O S) (Set.range v)) (nullIdeal O S) B t)
    {d : Diff (ResidueField B)} (hd : d ∈ relative p.above)
    (seen : ∀ i, d (red B (v i/t) (p.into _ (subset_span (Set.mem_range_self i)))) = 0)
    {u : K} (hu : u ∈ span (baseRing O S) (Set.range v)) :
    d (red B (u/t) (p.into _ hu)) = 0 := by
  induction hu using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    exact seen i
  | zero =>
    have zz : red B (0/t) (p.into _ (Submodule.zero_mem _)) = 0 :=
      (red_zero _).mpr (by rw [zero_div];exact B.nonunits.zero_mem)
    rw [zz,map_zero]
  | add a b ha hb ia ib =>
    rw [red_sum _ (p.into a ha) (p.into b hb) (add_div a b t),map_add,ia,ib,add_zero]
  | smul a b hb ib =>
    have eq : d (red B a (p.above.base a.property)) = 0 := hd a
    rw [red_product _ (p.above.base a.property) (p.into b hb)
      (show a • b / t = (a:K)*(b/t) from mul_div_assoc (a:K) b t),d.leibniz,ib,eq,smul_zero,smul_zero,zero_add]

end
end MultiplicationBudget.ProjectiveSections
