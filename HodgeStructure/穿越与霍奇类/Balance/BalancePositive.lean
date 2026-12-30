import BalanceDual
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Matrix.DotProduct

namespace JointSlope
open Finset
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t m u : I → ℝ}
variable {T : Type*} {a b : T → I}

def arc (a b : T → I) (i j : I) := ∃ e, a e = i ∧ b e = j

def connects (E : I → I → Prop) :=
  ∀ S : Finset I, Upper E S → S.Nonempty → S ≠ univ →
    ∃ i j, E i j ∧ i ∉ S ∧ j ∈ S

theorem join (hm : stable E m) : connects E := by
  classical
  intro S hs he hn
  by_contra! h
  have h' : Upper E Sᶜ := by
    intro i j hij hi
    exact mem_compl.mpr (h i j hij (mem_compl.mp hi))
  have hne : Sᶜ.Nonempty := by
    by_contra hh
    apply hn
    apply eq_univ_iff_forall.mpr
    intro i
    exact by_contra (fun hi => hh ⟨i,mem_compl.mpr hi⟩)
  have hnu : Sᶜ ≠ univ := by
    intro hh
    obtain ⟨i,hi⟩ := he
    exact (mem_compl.mp (show i ∈ Sᶜ from hh.symm ▸ mem_univ i)) hi
  have hds := add_neg (hm.2 _ hs he hn) (hm.2 _ h' hne hnu)
  rw [sum_add_sum_compl,hm.1] at hds
  exact (lt_irrefl _) hds

variable [Fintype T] [DecidableEq I]

def atom (s : I → ℝ) (a b : T → I) (e : T) : I → ℝ :=
  (-s (b e)/(s (a e)-s (b e))) • Pi.single (a e) 1 +
  (s (a e)/(s (a e)-s (b e))) • Pi.single (b e) 1

def allocation (s : I → ℝ) (a b : T → I) (r : T → ℝ) :=
  ∑ e, r e • atom s a b e

omit [Fintype T] in
theorem read (i j : I) (f : I → ℝ) (x y : ℝ) :
    (∑ k, (x • (Pi.single i 1 : I → ℝ) + y • (Pi.single j 1 : I → ℝ)) k * f k) =
        x*f i + y*f j := by
  simp [Pi.single_apply,add_mul,sum_add_distrib]

omit [Fintype T] in
theorem readBond (e : T) (u : I → ℝ) :
    (∑ k, atom s a b e k * u k) = bond s u (a e) (b e) := by
  rw [atom,read,bond]
  ring

theorem average (u : I → ℝ) (r : T → ℝ) :
    (∑ k, allocation s a b r k * u k) =
    ∑ e, r e * bond s u (a e) (b e) := by
  simp only [allocation,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [←mul_sum,readBond]

theorem mass (hp : bipolar (arc a b) s) {r : T → ℝ} (hr : ∑ e, r e = 1) :
    ∑ k, allocation s a b r k = 1 := by
  have h (e : T) : bond s (fun _ => 1) (a e) (b e) = 1 := by
    have hx := hp.2 _ _ ⟨e,rfl,rfl⟩
    rw [bond,mul_one,mul_one,div_self (sub_pos.mpr (lt_trans hx.2 hx.1)).ne']
  have hh := average (a:=a) (b:=b) (s:=s) (fun _ => 1) r
  simpa only [h,mul_one,hr] using hh

theorem zero (r : T → ℝ) :
    ∑ k, allocation s a b r k * s k = 0 := by
  rw [average]
  apply sum_eq_zero
  intro e _
  rw [bond,mul_comm (s (a e)),sub_self,zero_div,mul_zero]

end
end JointSlope
