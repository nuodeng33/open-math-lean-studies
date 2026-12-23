module

public import WitnessRows.Main
public import Mathlib.Algebra.BigOperators.Expect

@[expose] public section
namespace MultiplicationBudget.WitnessSampling
open WitnessRows Finset
noncomputable section

open scoped BigOperators Pointwise
variable {A D : Finset ℤ} {h R : ℕ} {w : Quad} {i j k : Fin h}

abbrev Draw (h : ℕ) (D : Finset ℤ) := Fin h → D
abbrev Edge (h : ℕ) := Fin h × Fin h
abbrev Index (h : ℕ) := Edge h × Quad

def exchange (i : Fin h) (p : Draw h D × D) : Draw h D × D :=
  (Function.update p.1 i p.2,p.1 i)

lemma exchange_twice (i : Fin h) : Function.Involutive (exchange (D := D) i) := by
  rintro ⟨f,d⟩
  simp [exchange,Function.update_idem]

/-- Resampling one coordinate of an independent uniform tuple
does not alter its law. The tuple can have repeated values. -/
lemma resample [Nonempty D] (i : Fin h) (g : Draw h D → ℝ) :
    (𝔼 f, g f) = 𝔼 f, 𝔼 z : D, g (Function.update f i z) := by
  let e := (exchange_twice (D := D) i).toPerm
  have eq := Fintype.expect_equiv e
    (fun p => g (Function.update p.1 i p.2)) (fun p => g p.1) (fun _ => rfl)
  rw [←univ_product_univ,expect_product,expect_product] at eq
  simp only [Fintype.expect_const] at eq
  exact eq.symm

def hit (x y : ℤ) : ℝ := if x=y then 1 else 0

lemma hit_mean {d : ℤ} (hd : d ∈ D) : (𝔼 z : D, hit z.val d) = 1/(D.card:ℝ) := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_coe]
  rw [sum_eq_single (⟨d,hd⟩ : D)]
  · simp [hit]
  · exact fun z _ ne => ite_eq_right (fun he => ne (Subtype.ext he))
  simp

lemma hit_nonneg (x y : ℤ) : 0 ≤ hit x y := by unfold hit;split <;> norm_num

def weight (p : Edge h) (w : Quad) (f : Draw h D) :=
  hit (f p.1).val w.2.1 * hit (f p.2).val w.2.2

lemma weight_nonneg (p : Edge h) (w : Quad) (f : Draw h D) : 0 ≤ weight p w f :=
  mul_nonneg (hit_nonneg ..) (hit_nonneg ..)

lemma atom [Nonempty D] (i : Fin h) {d : ℤ} (hd : d ∈ D) :
    (𝔼 f : Draw h D, hit (f i).val d) = 1/(D.card:ℝ) := by
  rw [resample i]
  simp only [Function.update_self,hit_mean hd,Fintype.expect_const]

lemma weight_mean [Nonempty D] {p : Edge h} (ne : p.1 ≠ p.2)
    (mem : w ∈ witnesses A D R) : (𝔼 f : Draw h D, weight p w f) = 1/(D.card:ℝ)^2 := by
  obtain ⟨_,_,d,e,_⟩ := quad_mem.mp (mem_filter.mp mem).1
  rw [resample p.1]
  simp only [weight,Function.update_self,Function.update_of_ne ne.symm,
    ←expect_mul,hit_mean d,←mul_expect,atom p.2 e]
  rw [one_div,one_div,←inv_pow,sq]

end
end MultiplicationBudget.WitnessSampling
