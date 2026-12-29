import SlotMenu

noncomputable section
open Finset
namespace SlotCharge

/-- The second coordinate is paid for by incidences with unordered pairs. -/
inductive Batch : ℝ → ℝ → Prop where
  | many {ι : Type} [Fintype ι] [DecidableEq ι]
      {p : Finset (Finset ι)} {a b : ℝ}
      (hb : b = 0 ∨ 4 < Fintype.card ι) (hp : ∀ s ∈ p, s.card = 2)
      (hn : 9 ≤ p.card) (hw : ∀ x : Word ι, 0 ≤ mass a b x) :
      Batch (∑ x, mass a b x * max (read p x) 0)
        ((p.card : ℝ) * ∑ x : Word ι, mass a b x)
  | four {X : Type} [Fintype X] (w : X → ℝ) (a b c d : X → Bool)
      (f : X → ℝ) (hf : ∀ i, f i = value (sign (a i)) (sign (b i)) (sign (c i)) (sign (d i)))
      (h1 : ∑ i, w i * f i = 0) (hw : ∀ i, 0 ≤ w i) {z : ℝ}
      (hcap : (6*(∑ i, w i) ≤ z ∧
          4*(∑ i, w i * (sign (a i)*sign (b i)*sign (c i)*sign (d i))) ≤ ∑ i, w i)
           ∨ 9*(∑ i, w i) ≤ z) :
      Batch (∑ i, w i * max (f i) 0) z
  | zero : Batch 0 0
  | add {u v p q : ℝ} (a : Batch u p) (b : Batch v q) : Batch (u+v) (p+q)
  | limit {u v p q : ℝ} (a : Batch u p) (hu : v ≤ u) (hp : p ≤ q) : Batch v q

theorem prodBound (x y u v : Bool) : sign x * sign y * sign u * sign v ≤ 1 := by
  cases x <;> cases y <;> cases u <;> cases v <;> norm_num [sign]

theorem batchBound {u z : ℝ} (g : Batch u z) : 6*u ≤ z := by
  induction g with
  | many hb hp hn hw => exact menu hb hp hn hw
  | four w a b c d f hf h1 hw hcap =>
    have e := fourTotal w a b c d f hf h1
    have h0 : (0:ℝ) ≤ ∑ i, w i := sum_nonneg (fun i _ => hw i)
    have h2 : ∑ i, w i * (sign (a i)*sign (b i)*sign (c i)*sign (d i)) ≤ ∑ i, w i :=
      sum_le_sum (fun i _ => mul_le_of_le_one_right (hw i) (prodBound _ _ _ _))
    rcases hcap with ⟨l,r⟩|h9 <;> linarith
  | zero => norm_num
  | add _ _ ih jh => linarith
  | limit _ _ _ ih => linarith

theorem combine {X : Type} [Fintype X] {u z : X → ℝ} (h : ∀ i, Batch (u i) (z i)) :
    Batch (∑ i, u i) (∑ i, z i) := by
  classical
  suffices t : ∀ s : Finset X, Batch (∑ i ∈ s, u i) (∑ i ∈ s, z i) from t _
  intro s
  induction s using Finset.induction with
  | empty => simpa using Batch.zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact Batch.add (h i) ih

end SlotCharge
