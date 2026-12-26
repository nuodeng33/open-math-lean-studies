module

public import TensorFrontiers.TR10.Cubic.Local.Gauge
public import TensorFrontiers.TR10.Cubic.Local.Chart

/-! Bilinear forms on a star. Projecting away a row family with self-orthogonal reduction controls both slots at once. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Local

variable {R : Type} [CommRing R] {ι κ : Type}


open scoped Matrix

def starForm (S : Finset κ) (q x y : κ → R) : R :=
  ∑ t ∈ S, q t * x t * y t

theorem star_swap (S : Finset κ) (q x y : κ → R) :
    starForm S q x y = starForm S q y x := by
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem star_smul (S : Finset κ) (q x y : κ → R) (a : R) :
    starForm S q x (a • y) = a * starForm S q x y := by
  unfold starForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [Pi.smul_apply,smul_eq_mul]
  ring

theorem star_sub (S : Finset κ) (q x y z : κ → R) :
    starForm S q x (y - z) = starForm S q x y - starForm S q x z := by
  simp [starForm,mul_sub,Finset.sum_sub_distrib]

theorem star_res (σ : Place R) (S : Finset κ) (q x y : κ → R) :
    σ.res (starForm S q x y) =
      starForm S (σ.res ∘ q) (σ.res ∘ x) (σ.res ∘ y) := by
  simp [starForm, map_sum]

def rows (P : Matrix κ ι R) (B : Finset ι) (a : ι → R) : κ → R :=
  fun t => ∑ j ∈ B, a j * P t j

theorem star_rows (S : Finset κ) (q x : κ → R)
    (P : Matrix κ ι R) (B : Finset ι) (a : ι → R) :
    starForm S q x (rows P B a) = ∑ j ∈ B, a j * starForm S q x (fun t => P t j) := by
  simp only [starForm, rows, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro t _
  ring

def cut [DecidableEq κ] (S : Finset κ) (v : κ → R) : κ → R :=
  fun t => if t ∈ S then v t else 0

def block [DecidableEq κ] [DecidableEq ι] (P : Matrix κ ι R) (S : Finset κ) (B : Finset ι) : Matrix κ ι R :=
  Matrix.of fun t j => if t ∈ S ∧ j ∈ B then P t j else 0

theorem block_eval [Fintype ι] [DecidableEq κ] [DecidableEq ι] (P : Matrix κ ι R) (S : Finset κ) (B : Finset ι) (a : ι → R) :
    block P S B *ᵥ a = cut S (rows P B a) := by
  funext t
  by_cases ht : t ∈ S
  · simp only [cut,rows,block,Matrix.mulVec,dotProduct,Matrix.of_apply,
      ht,true_and,ite_mul,zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,Finset.univ_inter]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  simp [cut,ht,block,Matrix.mulVec,dotProduct]

theorem res_block [DecidableEq κ] [DecidableEq ι] (σ : Place R) (P : Matrix κ ι R) (S : Finset κ) (B : Finset ι) :
    (block P S B).map σ.res = block (P.map σ.res) S B := by
  ext t i
  simp [block,apply_ite (⇑σ.res)]

theorem cut_res [DecidableEq κ] (σ : Place R) (S : Finset κ) (v : κ → R) :
    σ.res ∘ cut S v = cut S (σ.res ∘ v) := by
  funext t
  by_cases ht : t ∈ S <;> simp [cut,ht]

theorem res_rows (σ : Place R) (P : Matrix κ ι R) (B : Finset ι) (a : ι → R)
    (ha : σ.res ∘ a = 0) : σ.res ∘ rows P B a = 0 := by
  funext t
  simp only [Function.comp_apply,rows,map_sum,map_mul,Pi.zero_apply]
  exact Finset.sum_eq_zero (fun i _ => by rw [show σ.res (a i) = 0 from congrFun ha i,zero_mul])

end TensorFrontiers.TR10.Cubic.Local
