module

public import RA18.JointPrices
public import RA18.UnitPair
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FunProp

/-! At triangular support size the contact prices become a Parseval frame
in the very same coordinates that make the original rows unit vectors. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

open Filter Topology
open scoped Classical
namespace Joint

theorem decompose (hi : LinearIndependent ℝ (moment A))
    (hn : Fintype.card ι = r*(r+1)/2) (hu : ∀ i, sq (A i) = 1) (b : Fin r → ℝ) :
    ∃ v : ι → ℝ, (∑ i, v i) = sq b ∧
      ∀ x, (∑ i, v i * ((A *ᵥ x) i)^2) = (b ⬝ᵥ x)^2 := by
  have hs := hi.span_eq_top_of_card_eq_finrank' (by
    rwa [Module.finrank_pi,Sym2.card,Fintype.card_fin,Nat.choose_two_right,
      Nat.add_sub_cancel,mul_comm (r+1)])
  let B : Matrix Unit (Fin r) ℝ := Matrix.of fun _ => b
  have hb : moment B () ∈ Submodule.span ℝ (Set.range (moment A)) := by simp [hs]
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hb
  have h (x : Fin r → ℝ) : (∑ i, v i * ((A *ᵥ x) i)^2) = (b ⬝ᵥ x)^2 := by
    rw [moment_value,hv]
    have h' := moment_value B univ (fun _ => 1) x
    simpa [B,mulVec] using h'.symm
  refine ⟨v,?_,h⟩
  have he (k : Fin r) : (∑ i, v i * (A i k)^2) = b k ^ 2 := by
    simpa [mulVec_single_one] using h (Pi.single k 1)
  calc
    _ = ∑ i, v i * sq (A i) := sum_congr rfl fun i _ => by rw [hu,mul_one]
    _ = sq b := by
      simp only [sq,mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun k _ => he k

variable {z : ↥(tightSets A w) → Fin r → ℝ} {p : ↥(tightSets A w) → ℝ}

theorem Certificate.parseval (hp : Certificate A w z p) (hi : LinearIndependent ℝ (moment A))
    (hn : Fintype.card ι = r*(r+1)/2) (hu : ∀ i, sq (A i) = 1) (b : Fin r → ℝ) :
    ∑ S, p S * (b ⬝ᵥ z S)^2 = sq b := by
  obtain ⟨v,hv,hx⟩ := decompose hi hn hu b
  simp_rw [← hx,mul_sum]
  rw [sum_comm,← hv]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [mul_left_comm (p _) (v i),← mul_sum,hp.unit,mul_one]

theorem Certificate.linear (hp : Certificate A w z p) (hi : LinearIndependent ℝ (moment A))
    (hn : Fintype.card ι = r*(r+1)/2) (hu : ∀ i, sq (A i) = 1) (a b : Fin r → ℝ) :
    ∑ S, p S * (a ⬝ᵥ z S) * (b ⬝ᵥ z S) = a ⬝ᵥ b := by
  have he := hp.parseval hi hn hu (a+b)
  have h₁ : sq (a+b) = sq a + sq b + 2 * (a ⬝ᵥ b) := by
    simp only [sq,dotProduct,Pi.add_apply,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have h₂ : (∑ S, p S * ((a+b) ⬝ᵥ z S)^2) = (∑ S, p S * (a ⬝ᵥ z S)^2) +
      (∑ S, p S * (b ⬝ᵥ z S)^2) + 2 * (∑ S, p S * (a ⬝ᵥ z S) * (b ⬝ᵥ z S)) := by
    simp only [add_dotProduct,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [h₂,hp.parseval hi hn hu a,hp.parseval hi hn hu b,h₁] at he
  linarith

end Joint
end RA18.Weight
