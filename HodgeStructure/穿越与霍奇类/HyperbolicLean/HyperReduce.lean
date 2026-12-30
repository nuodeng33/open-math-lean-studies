import HyperModel
import Mathlib.Algebra.BigOperators.Fin

/-! The same integer certificates give injectivity over every residue ring. -/

namespace HyperModel
open Finset

variable {m : ℕ} {b : Fin m → Vec} {l : Fin m → Probe} {n : ℤ}

def lin (b : Fin m → Vec) (a : Fin m → ℤ) : Vec := fun j => ∑ i, a i * b i j

theorem read_lin (p : Probe) (b : Fin m → Vec) (a : Fin m → ℤ) :
    read p (lin b a) = ∑ i, a i * read p (b i) := by
  induction p with
  | nil => simp [read]
  | cons c p ih =>
    simp only [read,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp only [lin,mul_sum,mul_add,sum_add_distrib]
    apply congrArg (· + _)
    apply sum_congr rfl
    intro i _
    ring

theorem recovered (h : Valid b l) (a : Fin m → ℤ) (i : Fin m) :
    read (l i) (lin b a) = a i := by
  rw [read_lin]
  simp [h.2.2,mul_ite]

theorem read_dvd (p : Probe) {v : Vec} (hv : ∀ j, n ∣ v j) : n ∣ read p v := by
  induction p with
  | nil => simp [read]
  | cons c p ih =>
    exact dvd_add (dvd_mul_of_dvd_right (hv c.1) c.2) ih

theorem lin_inj (h : Valid b l) (a : Fin m → ℤ) :
    (∀ j, n ∣ lin b a j) ↔ ∀ i, n ∣ a i := by
  constructor
  · intro hv i
    rw [←recovered h a i]
    exact read_dvd _ hv
  · intro ha j
    exact dvd_sum fun i _ => dvd_mul_of_dvd_left (ha _) _

def last (b : Fin m → Vec) (t : ℤ) : Vec :=
  fun j => -(total b j) + if j = 18 then t else 0

def evaluate (b : Fin m → Vec) (t : ℤ) (a : Fin m → ℤ) (z : ℤ) : Vec :=
  fun j => lin b a j + z * last b t j

theorem collect (b : Fin m → Vec) (t : ℤ) (a : Fin m → ℤ) (z : ℤ) (j : Fin 20) :
    evaluate b t a z j =
      lin b (fun i => a i-z) j + if j = 18 then z*t else 0 := by
  simp only [evaluate,last,total,List.sum_ofFn,lin,sub_mul,sum_sub_distrib,←mul_sum]
  split <;> ring

theorem vanish18 (h : Valid b l) (a : Fin m → ℤ) : lin b a 18 = 0 := by
  simp [lin,fun i => (h.1 i).2.1]

theorem vanish19 (h : Valid b l) (a : Fin m → ℤ) : lin b a 19 = 0 := by
  simp [lin,fun i => (h.1 i).2.2]

theorem criterion (h : Valid b l) (a : Fin m → ℤ) (z t : ℤ) :
    (∀ j, n ∣ evaluate b t a z j) ↔ (∀ i, n ∣ a i-z) ∧ n ∣ z*t := by
  simp only [collect]
  constructor
  · intro hr
    have hd := hr 18
    rw [vanish18 h,zero_add,ite_eq_left rfl] at hd
    refine ⟨(lin_inj h (fun i => a i-z)).mp ?_,hd⟩
    intro j
    have hv := hr j
    split at hv
    · exact (dvd_add_left hd).mp hv
    · simpa using hv
  · rintro ⟨ha,hz⟩ j
    refine dvd_add ((lin_inj h (fun i => a i-z)).mpr ha j) ?_
    split
    · exact hz
    · exact dvd_zero _

end HyperModel
