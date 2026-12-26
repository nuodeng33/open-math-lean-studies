module

public import RA18.LinkLabels
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FunProp
import Mathlib.Algebra.BigOperators.Option

/-! Counting through every original label in any family that covers
the exterior of the unit sphere. Incomplete selections have one slot left. -/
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

def Serves (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (T : Finset ι) (c : Fin r → ℝ) :=
  ∀ x, x ≠ 0 → 0 < gap A w T x + (c ⬝ᵥ x)^2

abbrev Ready (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) :=
  {T : Finset ι // T.card + 1 = r ∧ ∃ c, Serves A w T c}

def Fills (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (U : Finset (Ready A w)) :=
  ∀ c : Fin r → ℝ, 1 < sq c → ∃ T ∈ U, Serves A w T.val c

def Hits (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (T : Finset ι) (i : ι) :=
  (∀ z, 0 ≤ gap A w T z + (A i ⬝ᵥ z)^2) ∧
    ∃ x, x ≠ 0 ∧ gap A w T x + (A i ⬝ᵥ x)^2 = 0

theorem hits_at (hm : Minimum A w)
    {U : Finset (Ready A w)} (hf : Fills A w U) (i : ι) (hi : sq (A i) = 1) :
    r ≤ (U.filter fun T => Hits A w T.val i).card := by
  by_contra! hs
  let z (T : Ready A w) := if h : Hits A w T.val i then Classical.choose h.2 else 0
  let M : Matrix (Ready A w) (Fin r) ℝ := Matrix.of z
  obtain ⟨x,hx,hq⟩ := small_cut M hs
  let P (S : Finset ι) := ∃ T ∈ U, T.val = S
  have hcover (b : Fin r → ℝ) (hb : 1 < sq b) :
      ∃ S, P S ∧ S.card+1=r ∧ Serves A w S b := by
    obtain ⟨T,hT,he⟩ := hf b hb
    exact ⟨_,⟨T,hT,rfl⟩,T.property.1,he⟩
  have hu (y : Fin r → ℝ) (hy : y ≠ 0) (ha : 0 ≤ A i ⬝ᵥ y)
      (hh : ∀ T ∈ U, Hits A w T.val i → y ⬝ᵥ z T = 0) : False := by
    obtain ⟨_,⟨T,hT,rfl⟩,ht⟩ :=
      tangent_restrict hm P hcover hi (old_blocked hm i) y hy ha
    have he : Hits A w T.val i := ⟨ht.psd,ht.kernel⟩
    have hz : z T ≠ 0 ∧ gap A w T.val (z T) + (A i ⬝ᵥ z T)^2 = 0 := by
      unfold z
      rw [dite_eq_left he]
      exact Classical.choose_spec he.2
    exact (right_ne_zero_of_mul (ht.sign _ hz.1 hz.2).ne') (hh T hT he)
  have hM (T) (hT : T ∈ U) (he : Hits A w T.val i) : x ⬝ᵥ z T = 0 := by
    rw [dotProduct_comm]
    exact hq T (mem_filter.mpr ⟨hT,he⟩)
  rcases le_total 0 (A i ⬝ᵥ x) with h|h
  · exact hu x hx h hM
  apply hu (-x) (neg_ne_zero.mpr hx) (by rwa [dotProduct_neg,neg_nonneg])
  intro T hT he
  rw [neg_dotProduct,hM T hT he,neg_zero]

theorem hits_le (hm : Minimum A w) (ht : ∑ i, w i < 1) (T : Ready A w) :
    (univ.filter fun i => Hits A w T.val i).card ≤ Fintype.card ι - r := by
  have hc := T.property.1
  obtain ⟨j,hj,x,hx⟩ := missing_extension hm.full hm.pos ht hm.lost hc
  have hs : (univ.filter fun i => Hits A w T.val i) ⊆ (insert j T.val)ᶜ := by
    intro i hi
    have h := (mem_filter.mp hi).2
    refine mem_compl.mpr fun he => ?_
    rcases mem_insert.mp he with rfl|hmem
    · rw [insert_link A w hj] at hx
      exact (h.1 x).not_gt hx
    exact fresh_label hm hc h.1 hmem
  have he := card_le_card hs
  rwa [card_compl,card_insert_of_notMem hj,hc] at he

theorem count (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hu : ∀ i, sq (A i) = 1) {U : Finset (Ready A w)} (hf : Fills A w U) :
    Fintype.card ι * r ≤ U.card * (Fintype.card ι - r) := by
  have h₁ (i) : r ≤ ∑ T ∈ U, if Hits A w T.val i then 1 else 0 := by
    rw [← sum_filter]
    simpa using hits_at hm hf i (hu i)
  have h₂ (T : Ready A w) :
      (∑ i, if Hits A w T.val i then 1 else 0) ≤ Fintype.card ι-r := by
    rw [← sum_filter]
    simpa using hits_le hm ht T
  have h₃ := sum_le_sum (s := univ) fun i _ => h₁ i
  rw [sum_comm (s:=univ) (t:=U)] at h₃
  have h₄ := h₃.trans (sum_le_sum (s:=U) fun T _ => h₂ T)
  simpa only [sum_const,card_univ,smul_eq_mul] using h₄

end Link
end RA18.Weight
