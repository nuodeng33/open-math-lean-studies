module

public import TensorFrontiers.TR19.Reduction.Values

/-! Separate any list of leading modes from an unchanged terminal tensor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TensorFrontiers.TR19

open Pencil Square Hurwitz
open scoped Matrix

variable {a k p q d : ℕ}

namespace Reduction

open Extension

variable (m : Fin d → ℕ)

def leftIdx : (L : List ℕ) → Index (shape L) × Index m ≃ Index (prependMany L m)
  | [] =>
    { toFun := fun u => u.2
      invFun := fun j => (fun i => Fin.elim0 i, j)
      left_inv := fun _ => Prod.ext (funext fun i => Fin.elim0 i) rfl
      right_inv := fun _ => rfl }
  | a :: L =>
    (((Equiv.prodCongr (idx a (shape L)).symm (Equiv.refl (Index m))).trans
      (Equiv.prodAssoc _ _ _)).trans
        (Equiv.prodCongr (Equiv.refl (Fin a)) (leftIdx L))).trans
          (idx a (prependMany L m))

def leftArgs : (L : List ℕ) → Inputs (shape L) × Inputs m ≃ Inputs (prependMany L m)
  | [] =>
    { toFun := fun u => u.2
      invFun := fun y => (fun i => Fin.elim0 i, y)
      left_inv := fun _ => Prod.ext (funext fun i => Fin.elim0 i) rfl
      right_inv := fun _ => rfl }
  | a :: L =>
    (((Equiv.prodCongr (args a (shape L)).symm (Equiv.refl (Inputs m))).trans
      (Equiv.prodAssoc _ _ _)).trans
        (Equiv.prodCongr (Equiv.refl (V a)) (leftArgs L))).trans
          (args a (prependMany L m))

theorem leftIdx_cons (L : List ℕ) (u : Fin a) (i : Index (shape L)) (j : Index m) :
    leftIdx m (a :: L) (idx a (shape L) (u,i),j) =
      idx a (prependMany L m) (u,leftIdx m L (i,j)) := by
  change idx a (prependMany L m)
    (((idx a (shape L)).symm (idx a (shape L) (u,i))).1,
      leftIdx m L (((idx a (shape L)).symm (idx a (shape L) (u,i))).2,j)) = _
  rw [Equiv.symm_apply_apply]

theorem leftArgs_cons (L : List ℕ) (u : V a) (x : Inputs (shape L)) (y : Inputs m) :
    leftArgs m (a :: L) (args a (shape L) (u,x),y) =
      args a (prependMany L m) (u,leftArgs m L (x,y)) := by
  change args a (prependMany L m)
    (((args a (shape L)).symm (args a (shape L) (u,x))).1,
      leftArgs m L (((args a (shape L)).symm (args a (shape L) (u,x))).2,y)) = _
  rw [Equiv.symm_apply_apply]

theorem coord_cons (u : V a) (x : Inputs m) (i : Fin a) (j : Index m) :
    coord (args a m (u,x)) (idx a m (i,j)) = u i * coord x j := by
  unfold coord
  rw [Fin.prod_univ_succ]
  rfl

theorem coord_split (L : List ℕ) (x : Inputs (shape L)) (y : Inputs m)
    (i : Index (shape L)) (j : Index m) :
    coord (leftArgs m L (x,y)) (leftIdx m L (i,j)) = coord x i * coord y j := by
  induction L with
  | nil =>
    change coord y j = coord x i * coord y j
    simp [coord]
  | cons a L ih =>
    obtain ⟨⟨u,x⟩,rfl⟩ := (args a (shape L)).surjective x
    obtain ⟨⟨v,i⟩,rfl⟩ := (idx a (shape L)).surjective i
    rw [leftArgs_cons,leftIdx_cons]
    erw [coord_cons,coord_cons,ih,mul_assoc]

theorem unit_split (L : List ℕ) (x : Inputs (shape L)) (y : Inputs m) :
    unitInputs (prependMany L m) (leftArgs m L (x,y)) ↔
      unitInputs (shape L) x ∧ unitInputs m y := by
  induction L with
  | nil => exact (and_iff_right (show unitInputs (shape []) x from fun i => Fin.elim0 i)).symm
  | cons a L ih =>
    obtain ⟨⟨u,x⟩,rfl⟩ := (args a (shape L)).surjective x
    rw [leftArgs_cons]
    change unitInputs (prepend a (prependMany L m)) _ ↔
      unitInputs (prepend a (shape L)) _ ∧ _
    rw [unit_args,unit_args,ih,and_assoc]

def flat (L : List ℕ) (A : Index (shape L) → Tensor m) : Tensor (prependMany L m) :=
  fun c => A ((leftIdx m L).symm c).1 ((leftIdx m L).symm c).2

theorem exists_flat (L : List ℕ) (T : Tensor (prependMany L m)) :
    ∃ A, T = flat m L A := by
  refine ⟨fun i j => T (leftIdx m L (i,j)),?_⟩
  funext c
  exact (congrArg T ((leftIdx m L).apply_symm_apply c)).symm

theorem frobSq_flat (L : List ℕ) (A : Index (shape L) → Tensor m) :
    frobSq (prependMany L m) (flat m L A) = ∑ i, frobSq m (A i) := by
  unfold frobSq
  rw [← (leftIdx m L).sum_comp, Fintype.sum_prod_type]
  simp [flat]

theorem contract_flat (L : List ℕ) (A : Index (shape L) → Tensor m)
    (x : Inputs (shape L)) (y : Inputs m) :
    contract (prependMany L m) (flat m L A) (leftArgs m L (x,y)) =
      contract m (value (shape L) A x) y := by
  change (∑ c, flat m L A c * coord (leftArgs m L (x,y)) c) = _
  rw [← (leftIdx m L).sum_comp,Fintype.sum_prod_type]
  simp only [flat,Equiv.symm_apply_apply,coord_split,contract,value,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => by unfold coord; ring

theorem spectral_flat (hm : ∀ i, 0 < m i) (L : List ℕ) (hL : ∀ a ∈ L, 0 < a)
    (A : Index (shape L) → Tensor m) :
    spectral (prependMany L m) (flat m L A) ≤ 1 ↔
      ∀ x, unitInputs (shape L) x → spectral m (value (shape L) A x) ≤ 1 := by
  have ht := prependMany_pos m hm L hL
  constructor
  · intro h x hx
    obtain ⟨y,hy,he⟩ := spectral_attained m hm (value (shape L) A x)
    rw [← he, ← contract_flat m L]
    exact (abs_contract_le_spectral _ ht _ _ ((unit_split m L _ _).mpr ⟨hx,hy⟩)).trans h
  · intro h
    obtain ⟨z,hz,he⟩ := spectral_attained _ ht (flat m L A)
    obtain ⟨⟨x,y⟩,rfl⟩ := (leftArgs m L).surjective z
    obtain ⟨hx,hy⟩ := (unit_split m L _ _).mp hz
    rw [← he,contract_flat]
    exact (abs_contract_le_spectral m hm _ _ hy).trans (h x hx)

end Reduction

end TensorFrontiers.TR19
