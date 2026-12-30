import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace StableFill
open Finset
noncomputable section
variable {I G : Type*} [Fintype I] [AddCommGroup G]

def plus (m : ℕ) (b : ℤ) := ((m:ℤ)-b).toNat
def minus (m : ℕ) (b : ℤ) := ((m:ℤ)+b).toNat

theorem count_eq {m : ℕ} {b : ℤ} (h : b.natAbs ≤ m) :
    (plus m b:ℤ)=(m:ℤ)-b ∧ (minus m b:ℤ)=(m:ℤ)+b ∧ plus m b+minus m b=2*m := by
  unfold plus minus
  omega

theorem adjust {m : ℕ} {b : ℤ} (h : b.natAbs ≤ m) (u v : G) :
    b • (u-v) + ((plus m b) • u + (minus m b) • v) = m • (u+v) := by
  obtain ⟨he,hf,_⟩ := count_eq h
  rw [←natCast_zsmul u,←natCast_zsmul v,he,hf,sub_zsmul,add_zsmul,
    natCast_zsmul,natCast_zsmul,zsmul_sub,nsmul_add]
  abel

def residue (u v : I → G) (b : I → ℤ) := ∑ i, b i • (u i-v i)
def topup (u v : I → G) (m : ℕ) (b : I → ℤ) :=
  ∑ i, ((plus m (b i)) • u i + (minus m (b i)) • v i)
def balanced (u v : I → G) (m : ℕ) := ∑ i, m • (u i+v i)

theorem adjust_all (u v : I → G) (m : ℕ) (b : I → ℤ) (h : ∀ i, (b i).natAbs ≤ m) :
    residue u v b + topup u v m b = balanced u v m := by
  unfold residue topup balanced
  rw [←sum_add_distrib]
  exact sum_congr rfl (fun i _ => adjust (h i) (u i) (v i))

end
end StableFill
