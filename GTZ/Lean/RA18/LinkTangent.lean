module

public import RA18.LinkContact
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FunProp
import Mathlib.Algebra.BigOperators.Option

/-! Every outward or tangential direction admits a strictly positive
first-order contact on the unit sphere. -/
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

variable {b : Fin r → ℝ}

structure Touch (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (b h : Fin r → ℝ)
    (T : Finset ι) : Prop where
  card : T.card+1 = r
  psd : ∀ x, 0 ≤ gap A w T x + (b ⬝ᵥ x)^2
  kernel : ∃ x, x ≠ 0 ∧ gap A w T x + (b ⬝ᵥ x)^2 = 0
  sign : ∀ x, x ≠ 0 → gap A w T x + (b ⬝ᵥ x)^2 = 0 → 0 < (b ⬝ᵥ x) * (h ⬝ᵥ x)

theorem tangent_restrict (hm : Minimum A w)
    (P : Finset ι → Prop)
    (cover : ∀ c : Fin r → ℝ, 1 < sq c → ∃ S : Finset ι,
      P S ∧ S.card+1=r ∧ ∀ x, x ≠ 0 → 0 < gap A w S x + (c ⬝ᵥ x)^2)
    (hb : sq b = 1) (ho : ¬ Completes A w b)
    (h : Fin r → ℝ) (hh : h ≠ 0) (ha : 0 ≤ b ⬝ᵥ h) :
    ∃ T : Finset ι, P T ∧ Touch A w b h T := by
  have hf : ∃ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∃ S : Finset ι, P S ∧ S.card+1=r ∧
      ∀ x, x ≠ 0 → 0 < gap A w S x + ((b+t • h) ⬝ᵥ x)^2 :=
    (small_positive.mono fun _ ht => cover _ (outward hb hh ha ht)).frequently
  obtain ⟨S,hf⟩ := Filter.frequently_exists.mp hf
  obtain ⟨t,⟨hP,hc,hs⟩,ht⟩ := (hf.and_eventually small_positive).exists
  have hp (x) : 0 ≤ gap A w S x + (b ⬝ᵥ x)^2 := by
    by_contra! hx
    have hx' : x ≠ 0 := by
      intro he
      rw [he,gap_zero,dotProduct_zero] at hx
      norm_num at hx
    have hf' : Continuous fun u : ℝ => gap A w S x + ((b+u • h) ⬝ᵥ x)^2 := by
      simp only [add_dotProduct,smul_dotProduct,smul_eq_mul]
      fun_prop
    obtain ⟨u,⟨_,_,hy⟩,hz⟩ := (hf.and_eventually (negative_near hf' (by simpa using hx))).exists
    exact (hy x hx').not_ge hz.le
  unfold Completes at ho
  push Not at ho
  obtain ⟨x,hx,hz⟩ := ho S hc
  refine ⟨S,hP,hc,hp,⟨x,hx,le_antisymm hz (hp x)⟩,?_⟩
  intro y hy he
  have hyb := detected hm hc hp hy he hs
  have ht' := hs y hy
  rw [add_dotProduct,smul_dotProduct,smul_eq_mul] at ht'
  have hyh : h ⬝ᵥ y ≠ 0 := by
    intro eq
    rw [eq,mul_zero,add_zero,he] at ht'
    exact lt_irrefl _ ht'
  by_contra! hneg
  have hn' := hneg.lt_of_ne (mul_ne_zero hyb hyh)
  have hf' : Continuous fun s : ℝ => 2*(b ⬝ᵥ y)*(h ⬝ᵥ y) + s*(h ⬝ᵥ y)^2 := by fun_prop
  obtain ⟨u,⟨_,_,hpos⟩,hu',hu''⟩ := (hf.and_eventually (small_positive.and
    (negative_near hf' (by linarith only [hn'])))).exists
  have hj := hpos y hy
  rw [add_dotProduct,smul_dotProduct,smul_eq_mul] at hj
  linarith only [hj,he,mul_neg_of_pos_of_neg hu' hu'']

theorem tangent (hm : Minimum A w) (hi : LinearIndependent ℝ (moment A))
    (hn : Fintype.card ι = r*(r+1)/2) (hu : ∀ i, sq (A i) = 1)
    (hb : sq b = 1) (ho : ¬ Completes A w b)
    (h : Fin r → ℝ) (hh : h ≠ 0) (ha : 0 ≤ b ⬝ᵥ h) :
    ∃ T : Finset ι, Touch A w b h T := by
  obtain ⟨T,_,ht⟩ := tangent_restrict hm (fun _ => True) (fun _ hc => by
    obtain ⟨S,hs,hx⟩ := outside hm hi hn hu hc
    exact ⟨S,trivial,hs,hx⟩) hb ho h hh ha
  exact ⟨T,ht⟩

end Link
end RA18.Weight
