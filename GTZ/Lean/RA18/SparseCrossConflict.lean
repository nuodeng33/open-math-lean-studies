module

public import RA18.SparseCrossReturn
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Strict cost below one forces a cancellation between two distinct labels on a single competing contact. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Universal
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

variable [DecidableEq ι] {x : Fin r → ℝ} {T : Finset ι}

omit [Fintype ι] [DecidableEq ι] in
def Conflict (v : ι → ℝ) (L : Finset ι) : Prop :=
  ∃ i ∈ L, ∃ j ∈ L, i ≠ j ∧ v i * v j < 0

omit [Fintype ι] [DecidableEq ι] in
private theorem conflict_of_lt (v : ι → ℝ) (L : Finset ι)
    (h : (∑ i ∈ L, v i)^2 < ∑ i ∈ L, (v i)^2) : Conflict v L := by
  by_contra hn
  apply h.not_ge
  rw [pow_two,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [pow_two,mul_sum]
  apply single_le_sum (f := fun j => v i * v j) _ hi
  intro j hj
  by_cases he : i = j
  · rw [he]
    exact mul_self_nonneg _
  exact le_of_not_gt fun h₀ => hn ⟨i,hi,j,hj,he,h₀⟩

namespace Data
variable (Q : Data A w)

omit [DecidableEq ι] in
private theorem specific (f : Tests A w → Finset ι) {a : ℝ} (ha : 0 < a)
    (h : (∑ S, Q.p S * (∑ i ∈ f S, mixed A x (Q.z S) i)^2) ≤ a * ∑ i, w i)
    (he : (∑ S, Q.p S * ∑ i ∈ f S, (mixed A x (Q.z S) i)^2) = a) :
    ∃ S, 0 < Q.p S ∧ Conflict (mixed A x (Q.z S)) (f S) := by
  have hh := h.trans_lt ((mul_lt_of_lt_one_right ha Q.budget).trans_eq he.symm)
  obtain ⟨S,_,hS⟩ := exists_lt_of_sum_lt hh
  have hp : 0 < Q.p S := (Q.cert.nonneg S).lt_of_ne fun hz => by
    rw [← hz,zero_mul,zero_mul] at hS
    exact (lt_irrefl _ hS)
  exact ⟨S,hp,conflict_of_lt _ _ (lt_of_mul_lt_mul_left hS hp.le)⟩

theorem exchange (hx : x ≠ 0) (hn : gap A w T x ≤ 0) :
    ∃ S, 0 < Q.p S ∧ Conflict (mixed A x (Q.z S)) (S.val \ T) :=
  Q.specific (fun S => S.val \ T) (Q.left_pos (I := Tᶜ) hx (by rwa [compl_compl]))
    (Q.outward T x hn) (Q.outward_energy T x)

theorem reverse (hi : Wins A w T) (hx : x ≠ 0) (hn : gap A w T x = 0) :
    ∃ S, 0 < Q.p S ∧ Conflict (mixed A x (Q.z S)) (T \ S.val) :=
  Q.specific (fun S => T \ S.val) (Q.left_pos (I := Tᶜ) hx (by rw [compl_compl];exact hn.le))
    (Q.inward hi hn) (Q.inward_energy hn)

end Data

theorem outward_pair (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hx : x ≠ 0) (hn : gap A w T x ≤ 0) :
    ∃ (S : Finset ι) (y : Fin r → ℝ), S.card = r ∧ Wins A w S ∧
      y ≠ 0 ∧ gap A w S y = 0 ∧ Conflict (mixed A x y) (S \ T) := by
  obtain ⟨Q⟩ := exists_data hm ht
  obtain ⟨S,_,hs⟩ := Q.exchange hx hn
  obtain ⟨hc,hi⟩ := mem_tight.mp S.property
  refine ⟨S.val,Q.z S,hc,hi,?_,Q.null S,hs⟩
  intro hz
  obtain ⟨i,_,j,_,_,h⟩ := hs
  simp [mixed,hz] at h

theorem inward_pair (hm : Minimum A w) (ht : ∑ i, w i < 1)
    (hi : Wins A w T) (hx : x ≠ 0) (hn : gap A w T x = 0) :
    ∃ (S : Finset ι) (y : Fin r → ℝ), S.card = r ∧ Wins A w S ∧
      y ≠ 0 ∧ gap A w S y = 0 ∧ Conflict (mixed A x y) (T \ S) := by
  obtain ⟨Q⟩ := exists_data hm ht
  obtain ⟨S,_,hs⟩ := Q.reverse hi hx hn
  obtain ⟨hc,h⟩ := mem_tight.mp S.property
  refine ⟨S.val,Q.z S,hc,h,?_,Q.null S,hs⟩
  intro hz
  obtain ⟨i,_,j,_,_,h⟩ := hs
  simp [mixed,hz] at h

end RA18.Weight.Universal
