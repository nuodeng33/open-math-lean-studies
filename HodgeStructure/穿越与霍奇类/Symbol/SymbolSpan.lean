import SymbolLoss
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity

noncomputable section
open Polynomial
namespace PeriodSymbols
variable {K : Type*} [Field K] {A B : K} {m : ℕ}
open Module

abbrev small (K : Type*) [Field K] (n : ℕ) := degreeLT K (n+1)

local instance finiteS (K : Type*) [Field K] (n : ℕ) :
    FiniteDimensional K (small K n) :=
  (degreeLTEquiv K (n+1)).symm.finiteDimensional

theorem dim_small (K : Type*) [Field K] (n : ℕ) : finrank K (small K n) = n+1 := by
  rw [small,(degreeLTEquiv K (n+1)).finrank_eq,finrank_pi,Fintype.card_fin]

theorem bounded {p : K[X]} {n : ℕ} : p ∈ small K n ↔ p.natDegree ≤ n := by
  rw [small,degreeLT_succ_eq_degreeLE,mem_degreeLE,natDegree_le_iff_degree_le]

variable {W : K[X]}

def comb (A B : K) (W : K[X]) (m j : ℕ) :
    ((small K j) × (small K j) × K) →ₗ[K] K[X] where
  toFun x := x.1.val*U A m + x.2.1.val*V B + (C x.2.2)*X^j*W
  map_add' := by
    intro x y
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,map_add]
    ring
  map_smul' := by
    intro a x
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,smul_eq_mul,RingHom.id_apply,
      map_mul,← C_mul']
    ring

theorem inject (h : Smooth A B) (hm : 2 ≤ m) (hW : Third A B m W)
    {j : ℕ} (hj : j ≤ m-2) : Function.Injective (comb A B W m j) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨a,b,c⟩ hr
  have ht := independent h hm hW (p:=a.val) (q:=b.val) (c:=c) hj (bounded.mp b.property) hr
  exact Prod.ext (Subtype.ext ht.1) (Prod.ext (Subtype.ext ht.2.1) ht.2.2)

theorem dim_comb (h : Smooth A B) (hm : 2 ≤ m) (hW : Third A B m W)
    {j : ℕ} (hj : j ≤ m-2) : finrank K (LinearMap.range (comb A B W m j)) = 2*j+3 := by
  have hr := (comb A B W m j).finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr (inject h hm hW hj),finrank_bot,add_zero,finrank_prod,
    finrank_prod,dim_small,finrank_self] at hr
  omega

def idealRow (A B : K) (W : K[X]) (m j : ℕ) :=
  LinearMap.range (comb A B W m j)

theorem single (A B : K) (W : K[X]) (m : ℕ) (z : K[X]) :
    z ∈ idealRow A B W m 0 ↔ row A B m W z := by
  constructor
  · rintro ⟨⟨p,q,c⟩,rfl⟩
    refine ⟨p.val.coeff 0, q.val.coeff 0, c,?_⟩
    change p.val*U A m + q.val*V B + C c*X^0*W = _
    rw [pow_zero,mul_one,← eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (bounded.mp p.property)),
      ← eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (bounded.mp q.property))]
  · rintro ⟨a,b,c,rfl⟩
    refine ⟨(⟨C a,bounded.mpr (by simp)⟩,⟨C b,bounded.mpr (by simp)⟩,c),?_⟩
    change C a*U A m + C b*V B + C c*X^0*W = _
    rw [pow_zero,mul_one]

end PeriodSymbols
end