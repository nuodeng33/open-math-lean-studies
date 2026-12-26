module

public import TensorFrontiers.TR10.HighDegree.Vandermonde

/-! A symmetric multilinear form factoring through two coordinates has border rank at most its order. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

def evalML (T : Tensor d n) :=
  MultilinearMap.mk (σ := RingHom.id ℂ) (M := fun _ : Fin d => Space n) (ev T)
    (by
      intro inst x i a b
      simp only [ev, Pi.add_apply, weight_update, add_mul, mul_add, sum_add_distrib])
    (by
      intro inst x i t a
      simp only [ev, weight_update, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ac_rfl)

variable {T : Tensor d n}

def Reproduces (T : Tensor d n) (i : Fin d) (P : Space n → Space n) : Prop :=
  ∀ w u, ev T (Function.update w i (P u)) = ev T (Function.update w i u)

def Binary (T : Tensor d n) : Prop :=
  ∃ (i : Fin d) (a b : Space n → ℂ) (p q : Space n),
    Reproduces T i (fun u => a u • p + b u • q)

theorem move_slot (hs : Symmetric T) (i j : Fin d) (w : Config d n) (u : Space n) :
    ev T (Function.update w j u) =
      ev T (Function.update (w ∘ Equiv.swap i j) i u) := by
  rw [← Function.update_comp_eq_of_injective w (Equiv.swap i j).injective,
    Equiv.swap_apply_left, ev_symmetric hs]

theorem Reproduces.all {P : Space n → Space n} {i : Fin d}
    (hp : Reproduces T i P) (hs : Symmetric T) (w : Config d n) :
    ev T (P ∘ w) = ev T w := by
  let z (I : Finset (Fin d)) : Config d n := fun j => if j ∈ I then P (w j) else w j
  have he (I : Finset (Fin d)) : ev T (z I) = ev T w := by
    induction I using Finset.induction_on with
    | empty =>
      rw [show z ∅ = w by funext j; simp [z]]
    | @insert j I hj ih =>
      have h₁ : z (insert j I) = Function.update (z I) j (P (w j)) := by
        funext k
        by_cases h : k = j
        · simp [h, z]
        simp [h, z]
      have h₂ : Function.update (z I) j (w j) = z I := by
        have hh : z I j = w j := by simp [z, hj]
        exact hh ▸ Function.update_eq_self j (z I)
      rw [h₁, move_slot hs i j, hp, ← move_slot hs i j, h₂, ih]
  rw [← he univ, show z univ = P ∘ w by funext j; simp [z]]

theorem binary_expansion (T : Tensor d n) (p q f g : Space n) (w : Word d n) :
    ev T (fun i => f (w i) • p + g (w i) • q) =
    ∑ I ∈ (univ : Finset (Fin d)).powerset,
      ev T (blend I q p) * bterm f g w I := by
  have hh (v : Word d n) :
      weight (fun i => f (w i) • p + g (w i) • q) v =
      ∑ I ∈ (univ : Finset (Fin d)).powerset, weight (blend I q p) v * bterm f g w I := by
    simp only [weight, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [add_comm (f _ * p _) (g _ * q _)]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [bterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← Finset.prod_mul_prod_compl I (fun i => blend I q p i (v i))]
    have hi : (∏ i ∈ I, blend I q p i (v i)) = ∏ i ∈ I, q (v i) :=
      Finset.prod_congr rfl fun i hi => by simp [blend, hi]
    have hc : (∏ i ∈ univ \ I, blend I q p i (v i)) = ∏ i ∈ univ \ I, p (v i) :=
      Finset.prod_congr rfl fun i hi => by simp [blend, (mem_sdiff.mp hi).2]
    rw [hi, Finset.compl_eq_univ_sdiff, hc]
    ac_rfl
  simp only [ev, hh, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem Binary.symBorder (hd : 0 < d) (hb : Binary T) (hs : Symmetric T) :
    SymBorder T d := by
  obtain ⟨i, a, b, p, q, hp⟩ := hb
  let f : Space n := fun k => a (Pi.single k 1)
  let g : Space n := fun k => b (Pi.single k 1)
  let m : ℕ → ℂ := fun s => ev T (blend (univ.filter (fun i : Fin d => i.val < s)) q p)
  have hval (I : Finset (Fin d)) :
      m I.card = ev T (blend I q p) := by
    apply ev_blend hs
    rw [Fin.card_filter_val_lt, min_eq_right (by simpa using Finset.card_le_univ I)]
  have he : T = binaryTensor d f g m := by
    funext w
    rw [← ev_basis T w, ← hp.all hs]
    have hh : ((fun u => a u • p + b u • q) ∘ basisWord w) =
        (fun j => f (w j) • p + g (w j) • q) := by
      funext j
      have hu : basisWord w j = Pi.single (w j) 1 := by
        funext k
        simp only [basisWord, Pi.single_apply]
      simp only [Function.comp_apply, hu, f, g]
    rw [hh, binary_expansion, binaryTensor]
    exact Finset.sum_congr rfl fun I _ => by rw [hval]
  rw [he]
  exact binary_limit hd m f g

end TensorFrontiers.TR10.HighDegree
