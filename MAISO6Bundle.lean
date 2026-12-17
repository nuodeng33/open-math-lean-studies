module

public import MAISO6Extend

@[expose] public section

/-! Add one fresh row per output block. The original covered core can
be shared because all added input indices are disjoint. -/
namespace MAIS.O6
noncomputable section
open MeasureTheory Filter Metric Set Topology
open scoped ENNReal
variable {p n : ℕ} {J : Type} {α δ : ℝ}

abbrev Bundle (J : Type) (n p : ℕ) := Fin p → Fin n → J
def mass (α : ℝ) (r : Bundle J n p) (c : Cols n p) (w : Params J p) :=
  ∏ i, weight α (r i) c w

theorem mass_meas [Fintype J] (α : ℝ) (r : Bundle J n p) (c : Cols n p) :
    Measurable (mass α r c) :=
  Finset.measurable_fun_prod _ fun _ _ => weight_meas _ _ _

theorem separated_cons {r : Rows n p} (h : Separated δ r) (y : Feature p) :
    Separated δ (Fin.cons y r) := by
  intro e he ht
  exact h e he (fun i => by simpa using ht i.succ)

theorem weight_invariant [DecidableEq J] {r : Fin n → J} {j : J} (h : j ∉ range r)
    (c : Cols n p) (w : Params J p) (t : InputPair p) :
    weight α r c (w + addRow j t) = weight α r c w := by
  rw [weight,keyed_invariant h,weight]

theorem fresh_cons {j k : J} {r : Fin n → J} (hne : j ≠ k) (h : j ∉ range r) :
    j ∉ range (Fin.cons k r : Fin (n+1) → J) := by
  rintro ⟨i,hi⟩
  cases i using Fin.cases with
  | zero => exact hne (by simpa using hi.symm)
  | succ i => exact h ⟨i,by simpa using hi⟩

variable [Fintype J] (μ : Measure (Params J p)) [μ.IsAddHaarMeasure]

theorem extend_mass (ha : 0 < α) (ha' : α < 1) (hd : 0 < δ)
    {r : Bundle J n p} {c : Cols n p} {a : Cell p} {j : Fin p → J}
    (hj : Function.Injective j) (hdj : ∀ b i, j b ∉ range (r i))
    (hc : a ∉ range c) {x : Params J p}
    (hz : ∀ i, ∀ᶠ w in 𝓝 x, Separated δ (keyed (r i) w))
    (hm : LocalMoment μ x (mass α r c)) :
    LocalMoment μ x (mass α (fun i => Fin.cons (j i) (r i)) (Fin.cons a c)) := by
  classical
  let F (s : Finset (Fin p)) (i : Fin p) : Params J p → ℝ≥0∞ :=
    if i ∈ s then weight α (Fin.cons (j i) (r i)) (Fin.cons a c) else weight α (r i) c
  have hall (s : Finset (Fin p)) :
      LocalMoment μ x (fun w => ∏ i, F s i w) := by
    induction s using Finset.induction_on with
    | empty =>
      unfold mass at hm
      simpa [F] using hm
    | @insert b s hb ih =>
      let g (w : Params J p) := ∏ i ∈ Finset.univ.erase b, F s i w
      have hg : Measurable g := by
        apply Finset.measurable_fun_prod
        intro i _
        unfold F
        split <;> exact weight_meas _ _ _
      have hi (w : Params J p) (t : InputPair p) : g (w + addRow (j b) t) = g w := by
        apply Finset.prod_congr rfl
        intro i hi
        have hne := (Finset.mem_erase.mp hi).1
        unfold F
        split
        · exact weight_invariant (fresh_cons (hj.ne hne.symm) (hdj b i)) _ _ _
        · exact weight_invariant (hdj b i) _ _ _
      have hpre : (fun w => ∏ i, F s i w) = fun w => weight α (r b) c w * g w := by
        funext w
        rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
        simp [g,F,hb]
      have hpost : (fun w => ∏ i, F (insert b s) i w) =
          fun w => weight α (Fin.cons (j b) (r b)) (Fin.cons a c) w * g w := by
        funext w
        rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
        congr 1
        · simp [F]
        · apply Finset.prod_congr rfl
          intro i hi
          simp [F,(Finset.mem_erase.mp hi).1]
      rw [hpre] at ih
      rw [hpost]
      exact extend_weight μ ha ha' hd (hdj b b) hc (hz b) hg hi ih
  unfold mass
  simpa [F] using hall Finset.univ

#print axioms extend_mass
end
end MAIS.O6
