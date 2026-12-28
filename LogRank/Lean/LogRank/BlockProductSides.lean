module

public import LogRank.GridAverage

/-! Deleting small projections of a one-colour rectangle cover leaves a
large set on each side. The estimates allow arbitrary probability weights. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {X Y A B : Type} [Fintype A] [Fintype B]
  {f : X → Y → Bool} {k : ℕ} {c : Bool}

omit [Fintype A] in
private theorem weight_union [DecidableEq A] (p : A → ℝ) (hp : ∀ x, 0 ≤ p x)
    (U : Fin k → Finset A) (I : Finset (Fin k)) :
    ∑ x ∈ I.biUnion U, p x ≤ ∑ i ∈ I, ∑ x ∈ U i, p x := by
  let g (x : A) (i : Fin k) := if x ∈ U i then p x else 0
  have hs (x : A) (hx : x ∈ I.biUnion U) : p x ≤ ∑ i ∈ I, g x i := by
    obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp hx
    have he : g x i = p x := ite_eq_left hxi
    exact he.symm.le.trans (single_le_sum (f := g x)
      (fun j _ => by unfold g; split; exact hp x; exact le_rfl) hi)
  apply (sum_le_sum hs).trans
  rw [sum_comm]
  refine sum_le_sum fun i hi => ?_
  have hu : U i ⊆ I.biUnion U := fun x hx => mem_biUnion.mpr ⟨i,hi,hx⟩
  unfold g
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hu]

private theorem retain_side (p : A → ℝ) (hp : ∀ x, 0 ≤ p x) (hP : ∑ x, p x = 1)
    (U : Fin k → Finset A) :
    ∃ W : Finset A, 1/((k:ℝ)+1) ≤ ∑ x ∈ W, p x ∧
      ∀ i x, x ∈ W → x ∈ U i → 1/((k:ℝ)+1) ≤ ∑ z ∈ U i, p z := by
  classical
  let r : ℝ := 1/((k:ℝ)+1)
  let I := univ.filter fun i => (∑ z ∈ U i, p z) < r
  refine ⟨(I.biUnion U)ᶜ, ?_, ?_⟩
  · have hu : (∑ x ∈ I.biUnion U, p x) ≤ (k:ℝ)*r := by
      apply (weight_union p hp U I).trans
      apply (sum_le_sum (g := fun _ => r) (fun i hi => (mem_filter.mp hi).2.le)).trans
      rw [sum_const, nsmul_eq_mul]
      have hi : I.card ≤ k := (card_le_univ I).trans_eq (Fintype.card_fin k)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by unfold r; positivity)
    have hs := sum_add_sum_compl (I.biUnion U) p
    rw [hP] at hs
    have he : ((k:ℝ)+1)*r = 1 := mul_div_cancel₀ _ (by positivity)
    change r ≤ _
    linarith only [hs, hu, he]
  intro i x hx hxi
  exact le_of_not_gt fun h =>
    (mem_compl.mp hx) (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,hxi⟩)

theorem product_sides (hc : Covers f c k) (a : A → X) (b : B → Y) (p : A → ℝ) (q : B → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hP : ∑ x, p x = 1) (hq : ∀ y, 0 ≤ q y) (hQ : ∑ y, q y = 1) :
    ∃ (U : Finset A) (V : Finset B) (d : Bool),
      1/((k:ℝ)+1) ≤ ∑ x ∈ U, p x ∧ 1/((k:ℝ)+1) ≤ ∑ y ∈ V, q y ∧
      ∀ x ∈ U, ∀ y ∈ V, f (a x) (b y) = d := by
  classical
  obtain ⟨L,R,hLR⟩ := hc
  let U (i : Fin k) := univ.filter fun x : A => a x ∈ L i
  let V (i : Fin k) := univ.filter fun y : B => b y ∈ R i
  obtain ⟨W,hw,hw'⟩ := retain_side p hp hP U
  obtain ⟨Z,hz,hz'⟩ := retain_side q hq hQ V
  by_cases he : ∃ x ∈ W, ∃ y ∈ Z, f (a x) (b y) = c
  · obtain ⟨x,hx,y,hy,hxy⟩ := he
    obtain ⟨i,hi,hj⟩ := (hLR _ _).mp hxy
    refine ⟨U i, V i, c, hw' i x hx (mem_filter.mpr ⟨mem_univ _,hi⟩),
      hz' i y hy (mem_filter.mpr ⟨mem_univ _,hj⟩), ?_⟩
    exact fun u hu v hv => (hLR _ _).mpr ⟨i,(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩
  refine ⟨W,Z,!c,hw,hz,fun x hx y hy => ?_⟩
  have hn : f (a x) (b y) ≠ c := fun h => he ⟨x,hx,y,hy,h⟩
  cases c <;> cases h : f (a x) (b y) <;> simp_all only [ne_eq,not_true_eq_false,Bool.not_true,
    Bool.not_false]

end LogRank.BlockLift
