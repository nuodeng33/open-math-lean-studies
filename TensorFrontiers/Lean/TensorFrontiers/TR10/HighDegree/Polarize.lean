module

public import TensorFrontiers.TR10.HighDegree.Evaluation

/-! Finite polarization over signs converts pointwise diagonal convergence into entrywise convergence. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

def sign (b : Bool) : ℂ := if b then -1 else 1

abbrev Mask (d : ℕ) := Fin d → Bool

def parity (s : Mask d) : ℂ := ∏ i, sign (s i)

def mix (x : Config d n) (s : Mask d) : Space n :=
  fun k => ∑ i, sign (s i) * x i k

def flip (i : Fin d) (s : Mask d) : Mask d := Function.update s i (!s i)

theorem flip_inv (i : Fin d) : Function.Involutive (flip i) := by
  intro s
  funext j
  by_cases h : j = i
  · simp [flip, h]
  simp [flip, h]

theorem flip_parity (i : Fin d) (s : Mask d) : parity (flip i s) = - parity s := by
  unfold parity
  rw [← Finset.mul_prod_erase _ (fun t => sign (flip i s t)) (mem_univ i),
    ← Finset.mul_prod_erase _ (fun t => sign (s t)) (mem_univ i), ← neg_mul]
  have h : sign (flip i s i) = -sign (s i) := by
    simp only [flip, Function.update_self]
    cases s i <;> simp [sign]
  rw [h]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [flip, Function.update_of_ne (mem_erase.mp hj).1]

theorem parity_sq (s : Mask d) : parity s * parity s = 1 := by
  unfold parity
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  cases s j <;> simp [sign]

theorem parity_sum (f : Fin d → Fin d) :
    (∑ s : Mask d, parity s * parity (s ∘ f)) =
      if Function.Surjective f then (Fintype.card (Mask d) : ℂ) else 0 := by
  by_cases h : Function.Surjective f
  · rw [ite_eq_left h]
    let e := Equiv.ofBijective f
      ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨h, rfl⟩)
    have he (s : Mask d) : parity (s ∘ f) = parity s :=
      Equiv.prod_comp e fun j => sign (s j)
    simp [he, parity_sq]
  rw [ite_eq_right h]
  unfold Function.Surjective at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  let e : Equiv.Perm (Mask d) := (flip_inv i).toPerm
  have hflip (s : Mask d) : e s ∘ f = s ∘ f := by
    funext j
    exact Function.update_of_ne (hi j) _ _
  have hh := Equiv.sum_comp e (fun s : Mask d => parity s * parity (s ∘ f))
  have hs (s : Mask d) : parity (e s) = -parity s := flip_parity _ _
  simp only [hs, hflip, neg_mul, sum_neg_distrib] at hh
  exact neg_eq_self.mp hh

theorem ev_mix (T : Tensor d n) (x : Config d n) (s : Mask d) :
    ev T (fun _ => mix x s) =
    ∑ f : Fin d → Fin d, parity (s ∘ f) * ev T (x ∘ f) := by
  simp only [ev, weight, mix, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib]
  unfold parity
  simp only [Function.comp_apply]
  ac_rfl

def mult (d : ℕ) : ℂ :=
  (Fintype.card (Mask d) : ℂ) *
    ((univ.filter (Function.Surjective : (Fin d → Fin d) → Prop)).card : ℂ)

theorem mult_ne (d : ℕ) : mult d ≠ 0 := by
  have hc : 0 < (univ.filter (Function.Surjective : (Fin d → Fin d) → Prop)).card :=
    Finset.card_pos.mpr ⟨id, mem_filter.mpr ⟨mem_univ _, Function.surjective_id⟩⟩
  have hh : 0 < Fintype.card (Mask d) := Fintype.card_pos
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hh.ne') (Nat.cast_ne_zero.mpr hc.ne')

theorem polarization {T : Tensor d n} (hs : Symmetric T) (x : Config d n) :
    (∑ s : Mask d, parity s * ev T (fun _ => mix x s)) = mult d * ev T x := by
  simp only [ev_mix, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hh (f : Fin d → Fin d) :
      (∑ s : Mask d, parity s * (parity (s ∘ f) * ev T (x ∘ f))) =
      if Function.Surjective f then (Fintype.card (Mask d) : ℂ) * ev T x else 0 := by
    simp only [← mul_assoc, ← Finset.sum_mul, parity_sum]
    by_cases h : Function.Surjective f
    · let e := Equiv.ofBijective f
        ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨h, rfl⟩)
      have hE : ev T (x ∘ f) = ev T x := ev_symmetric hs e x
      simp [h, hE]
    simp [h]
  simp only [hh, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mult]
  rw [← mul_assoc, mul_comm _ (Fintype.card (Mask d) : ℂ)]

theorem diagonal_limit {T : Tensor d n} (hs : Symmetric T) (P : ℕ → Powers n r)
    (h : ∀ x, Tendsto (fun s => ev (powers d (P s)) (fun _ => x)) atTop
      (𝓝 (ev T (fun _ => x)))) : SymBorder T r := by
  apply (symBorder_iff T r).mpr
  refine ⟨P, tendsto_pi_nhds.mpr fun w => ?_⟩
  have ht : Tendsto (fun t => ∑ s : Mask d, parity s *
      ev (powers d (P t)) (fun _ => mix (basisWord w) s)) atTop
      (𝓝 (∑ s : Mask d, parity s * ev T (fun _ => mix (basisWord w) s))) :=
    tendsto_finsetSum _ fun s _ => tendsto_const_nhds.mul (h _)
  have he (t : ℕ) := polarization (powers_symmetric d (P t)) (basisWord w)
  rw [polarization hs] at ht
  have hm := (tendsto_const_nhds (x := (mult d)⁻¹)).mul ht
  simpa only [he, ev_basis, inv_mul_cancel_left₀ (mult_ne d)] using hm

end TensorFrontiers.TR10.HighDegree
