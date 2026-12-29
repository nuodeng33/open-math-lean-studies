module

public import LogRank.MotionCatalog

/-! Encoding the relevant coarsening of a subgroup with the large Fourier coefficients. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {K H : AddSubgroup G} {B S U : Finset G}
variable {J : Type} [Fintype J] {F : G → Matrix J J ℝ} {v : G → J → ℝ}

def Retains (χ : I → G → ℝ) (F : G → Matrix J J ℝ) (p : ℕ) (H K : AddSubgroup G) :=
  H ≤ K ∧ ∀ i, χ i ∈ heavy χ F p → trivialOn χ H i → trivialOn χ K i

def indexAt (H : AddSubgroup G) (e : ℕ) := Fintype.card G ≤ 2^e * (points H).card

theorem dictionary [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (hf : ∀ x, Contractive (F x)) (hl : Fintype.card J ≤ 2^d) (p e : ℕ) :
    ∃ D : Finset (AddSubgroup G), D.card ≤ 2^((2*p+d+1)*e) ∧
      ∀ H, indexAt H e → ∃ K ∈ D, indexAt K e ∧ Retains χ F p H K := by
  obtain ⟨C,hc,hr⟩ := representatives (heavy χ F p) χ (fun a ha => by
    obtain ⟨i,_,hi⟩ := mem_image.mp (mem_filter.mp ha).1
    exact ⟨i,hi⟩)
  refine ⟨catalog hχ C e,?_,?_⟩
  · apply (catalog_card _ _ _).trans
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    have he : C.card ≤ 2^(2*p+d) := by
      rw [pow_add]
      exact hc.trans ((heavy_count hχ hf p).trans (Nat.mul_le_mul_left _ hl))
    exact Nat.succ_le_of_lt (few he)
  intro H hH
  have he : (points (⊤ : AddSubgroup G)).card ≤ 2^e * (points H).card := by
    rw [all_points,card_univ]
    exact hH
  obtain ⟨K,hk,hsub,hkill⟩ := coarser hG hχ C he le_top
    (k := 0) (by simp [catalog])
  rw [zero_add] at hk
  refine ⟨K,hk,le_trans hH (Nat.mul_le_mul_left _ (points_le hsub)),hsub,?_⟩
  intro i hi hi'
  obtain ⟨j,hj,he⟩ := hr i hi
  have hh (V : AddSubgroup G) : trivialOn χ V j ↔ trivialOn χ V i := by
    unfold trivialOn
    rw [he]
  exact (hh K).mp (hkill _ hj ((hh H).mpr hi'))

theorem indicator (hχ : Signs χ) (hb : B.Nonempty) :
    (∑ i, (avg B (χ i))^2) * (B.card:ℝ) = (Fintype.card I:ℝ) := by
  have ht := energy_formula hχ (fun x => if x ∈ B then 1 else 0)
  have hu (i) : coef χ i (fun x => if x ∈ B then 1 else 0) =
      (B.card:ℝ) * avg B (χ i) := by
    simp [avg_times hb,coef]
  have hh : (∑ x, (if x ∈ B then (1:ℝ) else 0)^2) = B.card := by simp [ite_pow]
  simp only [hu,mul_pow,← Finset.mul_sum,hh] at ht
  apply mul_right_cancel₀ (card_real hb).ne'
  exact (show _ = (B.card:ℝ)^2 * ∑ i, (avg B (χ i))^2 by ring).trans ht

end LogRank.Motion
