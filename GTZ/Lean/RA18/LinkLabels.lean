module

public import RA18.LinkTangent
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FunProp
import Mathlib.Algebra.BigOperators.Option

/-! Strictly signed contacts at the existing labels of a triangular
minimum. Each nonzero tangent direction has both signs. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r s n : ℕ}
    {A : Matrix ι (Fin r) ℝ} {B : Matrix ι (Fin s) ℝ} {w : ι → ℝ}

open Filter Topology
open scoped Classical
namespace Link

variable {T : Finset ι} {i : ι}

theorem fresh_label (hm : Minimum A w) (hc : T.card+1 = r)
    (hp : ∀ x, 0 ≤ gap A w T x + (A i ⬝ᵥ x)^2) : i ∉ T := by
  intro hi
  obtain ⟨x,hx,he⟩ := small_cut A (show T.card < r by omega)
  have hu := hp x
  rw [gap,sum_eq_zero (fun j hj => by rw [he j hj];norm_num),
    (show A i ⬝ᵥ x = 0 from he i hi)] at hu
  linarith only [hu,cost_pos hm.full hm.pos hx]

theorem insert_link (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (hn : i ∉ T) (x : Fin r → ℝ) :
    gap A w (insert i T) x = gap A w T x + (A i ⬝ᵥ x)^2 := by
  rw [gap,sum_insert hn,gap]
  change (A i ⬝ᵥ x)^2 + _ - _ = _
  ring

theorem old_blocked (hm : Minimum A w) (i : ι) : ¬ Completes A w (A i) := by
  rintro ⟨T,hc,hs⟩
  have hp (x) : 0 ≤ gap A w T x + (A i ⬝ᵥ x)^2 := by
    by_cases hx : x = 0
    · simp [hx,gap_zero]
    exact (hs _ hx).le
  have hv := fresh_label hm hc hp
  obtain ⟨x,hx,he⟩ := hm.lost (insert i T) ((card_insert_of_notMem hv).trans hc)
  rw [insert_link A w hv] at he
  exact (hs x hx).not_ge he

def Signed (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (i : ι) (h : Fin r → ℝ) :=
  ∃ S : Finset ι, Effective A w S i ∧
    ∀ x, x ≠ 0 → gap A w S x = 0 → 0 < (A *ᵥ x) i * (h ⬝ᵥ x)

theorem old_tangent (hm : Minimum A w) (hi : LinearIndependent ℝ (moment A))
    (hn : Fintype.card ι = r*(r+1)/2) (hu : ∀ i, sq (A i) = 1)
    (i : ι) (h : Fin r → ℝ) (hh : h ≠ 0) (ha : 0 ≤ A i ⬝ᵥ h) :
    Signed A w i h := by
  obtain ⟨T,ht⟩ := tangent hm hi hn hu (hu i) (old_blocked hm i) h hh ha
  have hv := fresh_label hm ht.card ht.psd
  have hs (x) (hx : x ≠ 0) (he : gap A w (insert i T) x = 0) :
      0 < (A *ᵥ x) i * (h ⬝ᵥ x) := by
    rw [insert_link A w hv] at he
    exact ht.sign x hx he
  refine ⟨insert i T,⟨(card_insert_of_notMem hv).trans ht.card,mem_insert_self _ _,?_,?_,?_⟩,hs⟩
  · intro x
    rw [insert_link A w hv]
    exact ht.psd _
  · obtain ⟨x,hx,hz⟩ := ht.kernel
    exact ⟨x,hx,(insert_link A w hv x).trans hz⟩
  intro x hx he
  exact left_ne_zero_of_mul (hs x hx he).ne'

theorem two_signs (hm : Minimum A w) (hi : LinearIndependent ℝ (moment A))
    (hn : Fintype.card ι = r*(r+1)/2) (hu : ∀ i, sq (A i) = 1)
    (i : ι) (h : Fin r → ℝ) (hh : h ≠ 0) (ha : A i ⬝ᵥ h = 0) :
    Signed A w i h ∧ Signed A w i (-h) :=
  ⟨old_tangent hm hi hn hu i h hh ha.ge,
   old_tangent hm hi hn hu i (-h) (neg_ne_zero.mpr hh) (by rw [dotProduct_neg,ha,neg_zero])⟩

end Link
end RA18.Weight
