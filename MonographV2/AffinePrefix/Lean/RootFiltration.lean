module
public import RootAligned

/-! The filtration of the manuscript and its two leading layers. -/
@[expose] public section
namespace MF25.ChapterSix.RootGeneral
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800

open Polynomial
open scoped Polynomial

namespace Frame
variable (a : Frame)

def level (j : ℕ) : Submodule ℝ ℝ[X] :=
  ∑ i ∈ Finset.range (j+1), (Submodule.span ℝ {a.H})^(j-i) * a.E^i

theorem level_eq (j : ℕ) :
    a.level j = (a.E ⊔ Submodule.span ℝ {a.H})^j := by
  rw [level,←Submodule.add_eq_sup,add_pow]
  apply Finset.sum_congr rfl
  intro i hi
  have cast_one (k : ℕ) (hk : 0 < k) : (k : Submodule ℝ ℝ[X]) = 1 := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases k.eq_zero_or_pos with rfl|hp
      · simp
      rw [Nat.cast_succ,ih hp,Submodule.add_eq_sup,sup_idem]
  rw [cast_one _ (Nat.choose_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))),mul_one,mul_comm]

theorem mult (i j : ℕ) : a.level i * a.level j = a.level (i+j) := by
  rw [a.level_eq,a.level_eq,a.level_eq,pow_add]

theorem increasing (i : ℕ) : a.level i ≤ a.level (i+1) := by
  rw [a.level_eq,a.level_eq,pow_succ]
  intro f hf
  simpa only [mul_one] using Submodule.mul_mem_mul hf
    (show (1:ℝ[X]) ∈ a.E ⊔ Submodule.span ℝ {a.H} from Submodule.mem_sup_left a.one)

def FormAt (k : ℕ) (p : ℝ[X]) (c : ℝ) (A : ℝ[X]) :=
  A ∈ a.E ∧ Low (k*a.h) (p-a.H^k*(C c*a.H+A))

theorem extend_form (k : ℕ) {p A B : ℝ[X]} {c d : ℝ}
    (hf : a.FormAt k p c A) (hb : B ∈ a.E) :
    a.FormAt (k+1) (p*(C d*a.H+B)) (c*d)
      (C c*B + C d*A + C (A.coeff a.e * B.coeff a.e)) := by
  refine ⟨a.E.add_mem (a.E.add_mem (a.c_mul c hb) (a.c_mul d hf.1)) (a.constant _),?_⟩
  have high : (C d*a.H+B).natDegree ≤ a.h := by
    exact (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans a.height)
      ((a.cap _ hb).trans (by have := a.gap;omega)))
  have u := hf.2.mul high
  have w := (a.pair hf.1 hb).mul ((natDegree_pow_le (n:=k) (p:=a.H)).trans
    (Nat.mul_le_mul_left k a.height))
  rw [Nat.add_comm] at w
  rw [Nat.succ_mul,pow_succ,map_mul]
  convert u.add w using 1
  ring

theorem split {p : ℝ[X]} (hp : p ∈ a.E ⊔ Submodule.span ℝ {a.H}) :
    ∃ (d : ℝ) (B : ℝ[X]), B ∈ a.E ∧ p = C d*a.H+B := by
  obtain ⟨B,hB,f,hf,rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hf
  exact ⟨d,B,hB,by rw [smul_eq_C_mul,add_comm]⟩

theorem form (k : ℕ) {p : ℝ[X]} (hp : p ∈ a.level (k+1)) :
    ∃ (c : ℝ) (A : ℝ[X]), a.FormAt k p c A := by
  rw [a.level_eq] at hp
  induction k generalizing p with
  | zero =>
    rw [pow_one] at hp
    obtain ⟨d,B,hb,rfl⟩ := a.split hp
    exact ⟨d,B,hb,Or.inl (by rw [pow_zero,one_mul,sub_self])⟩
  | succ k ih =>
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro u hu v hv
      obtain ⟨c,A,h⟩ := ih hu
      obtain ⟨d,B,hb,rfl⟩ := a.split hv
      exact ⟨_,_,a.extend_form k (d:=d) h hb⟩
    intro u v hu hv
    obtain ⟨c,A,ha,hl⟩ := hu
    obtain ⟨d,B,hb,hr⟩ := hv
    refine ⟨c+d,A+B,a.E.add_mem ha hb,?_⟩
    rw [map_add]
    convert hl.add hr using 1
    ring

theorem leading (k : ℕ) {p A : ℝ[X]} {c : ℝ} (hf : a.FormAt k p c A) :
    p.coeff ((k+1)*a.h) = c := by
  have hg := a.gap
  have ha : A.natDegree < a.h := by have := a.cap _ hf.1; omega
  have hm := hf.2.eq_coeff ((k+1)*a.h) (by rw [Nat.succ_mul];omega)
  have hh := (natDegree_pow_le (p:=a.H) (n:=k)).trans (Nat.mul_le_mul_left k a.height)
  have dh : (C c*a.H+A).natDegree ≤ a.h :=
    (natDegree_add_le ..).trans (max_le ((natDegree_C_mul_le ..).trans a.height) ha.le)
  rw [coeff_sub,sub_eq_zero,Nat.succ_mul,coeff_mul_add_eq_of_natDegree_le hh dh,
    coeff_add,coeff_C_mul,a.top,coeff_eq_zero_of_natDegree_lt ha] at hm
  rw [Nat.succ_mul,hm,coeff_pow_of_natDegree_le a.height,a.top,one_pow,one_mul,mul_one,add_zero]

end Frame
#print axioms Frame.leading
#print axioms Frame.form
end
end MF25.ChapterSix.RootGeneral
