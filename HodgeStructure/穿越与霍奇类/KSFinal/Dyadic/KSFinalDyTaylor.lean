import ChordRead

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

variable {m h d : ℕ} {s c : ℤ} {P : ℤ[X]}

/-- One numerical condition at an arbitrary integer centre.  The same
    relation mechanism applies to X^h+1 and to X^h-1. -/
theorem jet_zero (s : ℤ) (hm : 0<m) (hd : m^d ∣ h) :
    hidden m d (taylor s (X^h-C (s^h))) := by
  intro i hi
  rcases i.eq_zero_or_pos with hz|hz
  · rw [hz,taylor_coeff_zero,eval_sub,eval_pow,eval_X,eval_C,sub_self]
    exact dvd_zero _
  rw [map_sub,taylor_X_pow,taylor_C,coeff_sub,coeff_X_add_C_pow,coeff_C,
    ite_eq_right hz.ne',sub_zero]
  apply dvd_mul_of_dvd_right
  exact_mod_cast choose_bound hm hd hz hi

def center (s : ℤ) (m : ℕ) (c : ℤ) := s-(m:ℤ)*c

theorem jet (s c : ℤ) (hm : 0<m) (hd : m^d ∣ h) :
    hidden m d (taylor (center s m c) (X^h-C (s^h))) := by
  intro i hi
  rcases i.eq_zero_or_pos with hz|hz
  · rw [hz,taylor_coeff_zero]
    have he := eval_bound (jet_zero s hm hd) (a := -((m:ℤ)*c))
      (dvd_neg.mpr (dvd_mul_right _ _))
    rw [taylor_eval,add_comm (-((m:ℤ)*c)) s] at he
    simpa only [center,sub_eq_add_neg,Nat.sub_zero] using he
  rw [map_sub,taylor_X_pow,taylor_C,coeff_sub,coeff_X_add_C_pow,coeff_C,
    ite_eq_right hz.ne',sub_zero]
  apply dvd_mul_of_dvd_right
  exact_mod_cast choose_bound hm hd hz hi

theorem centre_read (s c : ℤ) (m : ℕ) (p : ℤ[X]) :
    (m:ℤ) ∣ p.eval (center s m c) ↔ (m:ℤ) ∣ p.eval s := by
  have he : (m:ℤ) ∣ center s m c-s := by
    rw [center,sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have ht := dvd_trans he (sub_dvd_eval_sub _ _ p)
  exact ⟨fun h => by simpa using dvd_sub h ht,fun h => by simpa using dvd_add ht h⟩

def familyScore (s : ℤ) (m : ℕ) (c : ℤ) (T : Row d) :=
  ∑ i : Fin (d+1), (C ((m:ℤ)^(d-i.val))*(X-C (center s m c))^i.val)*
    (T (some i)-T none)

theorem original (m : ℕ) (c : ℤ) (T : Row d) :
    familyScore (-1) m c T = CycleRead.score m c T := rfl

theorem translated (s : ℤ) (m : ℕ) (c : ℤ) (T : Row d) :
    taylor (center s m c) (familyScore s m c T) =
       encode m (fun i : Fin (d+1) => taylor (center s m c) (T (some i)-T none)) := by
  simp only [familyScore,encode,map_sum,digit,taylor_mul,taylor_pow,taylor_C,taylor_X_sub_C]

theorem sync (hm : 0<m) (hh : hidden m d (taylor (center s m c) P))
    {T : Row d} (ht : P∣familyScore s m c T) (i : Fin (d+1)) :
    (m:ℤ)∣(T (some i)).eval s-(T none).eval s := by
  have he := (taylorAlgHom (center s m c)).map_dvd ht
  change taylor (center s m c) P ∣ taylor (center s m c) (familyScore s m c T) at he
  rw [translated] at he
  have ha := expose hm (factor hh he) i
  rwa [taylor_coeff_zero,centre_read,eval_sub] at ha

end Dyadic
end
end KSFinal
