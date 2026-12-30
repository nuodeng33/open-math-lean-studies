import FourWidth.Witness
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Submodule.Basic

namespace FourWidth
open Finset
variable {R K D E H : Type*} [CommRing R] [CommRing K]
    [CommRing D] [IsDomain D] [CommRing E] [IsDomain E] [CommRing H] [IsDomain H]
variable {π : R →+* D} {res : D →+* K}
variable {π' : R →+* E} {res' : E →+* K} {π'' : R →+* H} {res'' : H →+* K}
variable {X Y W : R}

theorem eval_total {I J : Type*} [Fintype I] [Fintype J] {z : I → R}
    (f : J → R) (t : J → I → R) (ht : ∀ j, Eval z (t j) = 0) :
    Eval z (∑ j, f j • t j) = 0 := by
  unfold Eval at *
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero (fun j _ => by simp only [mul_assoc,← Finset.mul_sum, ht, mul_zero])

theorem supply (hXY : X * Y = 0) (hXW : X * W = 0) (hYW : Y * W = 0)
    (ρ : R →+* K) (hs : Function.Surjective ρ) (n : ℕ) :
    ∃ f : (Fin n → K) → (Fin (n+2+1) → R), ∀ v,
      Eval (sample X Y W (n+2)) (f v) = 0 ∧
      f v ∈ Generated (sample X Y W (n+2)) 4 ∧
      ∀ j, ρ (f v (middle j)) = v j := by
  choose lift hl using hs
  choose t ht hgen hv using fun j : Fin n => coordinate hXY hXW hYW j
  refine ⟨fun v => ∑ j, lift (v j) • t j,?_⟩
  intro v
  refine ⟨eval_total _ _ ht,?_,?_⟩
  · exact Submodule.sum_mem _ (fun j _ => (Generated _ 4).smul_mem _ (hgen j))
  intro i
  simp [Finset.sum_apply,hv,hl]

theorem three_separate (hXY : X * Y = 0) (hXW : X * W = 0) (hYW : Y * W = 0)
    (hX : π X ≠ 0) (hY : π' Y ≠ 0) (hW : π'' W ≠ 0)
    (same : ∀ x, res (π x) = res' (π' x))
    (third : ∀ x, res (π x) = res'' (π'' x))
    (hs : Function.Surjective (res.comp π)) (n : ℕ) :
    ∃ f : (Fin n → K) → (Fin (n+2+1) → R),
      (∀ v, Eval (sample X Y W (n+2)) (f v) = 0 ∧
           f v ∈ Generated (sample X Y W (n+2)) 4) ∧
      ∀ v v', f v - f v' ∈ Generated (sample X Y W (n+2)) 3 ↔ v = v' := by
  obtain ⟨f,hf⟩ := supply hXY hXW hYW (res.comp π) hs n
  refine ⟨f,fun v => ⟨(hf v).1,(hf v).2.1⟩,?_⟩
  have hx : res (π X) = 0 := by
    rw [same, annihilator hY (show Y*X = 0 by rw [mul_comm,hXY]),map_zero]
  have hy : res' (π' Y) = 0 := by
    rw [←same, annihilator hX hXY,map_zero]
  intro v v'
  constructor
  · intro hv
    have hv' := three_zero (forward (n+2) hX hx hXY hXW) (backward _ hY hy hXY hYW)
      same hW (flat _ hW hXW hYW) third _ hv
    ext j
    have he := hv' (middle j)
    change res.comp π ((f v - f v') (middle j)) = 0 at he
    rw [Pi.sub_apply, map_sub, (hf v).2.2, (hf v').2.2] at he
    exact sub_eq_zero.mp he
  intro h
  rw [h,sub_self]
  exact (Generated _ 3).zero_mem

end FourWidth
