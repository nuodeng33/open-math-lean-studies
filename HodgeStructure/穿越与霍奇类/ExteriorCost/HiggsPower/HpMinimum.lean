import HpModels

namespace HiggsPower

def Covers (e : ℕ) : Prop := ∀ d ∈ sizes, Eligible d e

theorem single (e : ℕ) (h : 0 < e) : Covers e ↔ 210 ∣ e := by
  constructor
  · intro p
    have a := ((testModel 42 e h).mp (p 42 (by decide))).2
    have b := ((testModel 20 e h).mp (p 20 (by decide))).2
    have c := ((testModel 18 e h).mp (p 18 (by decide))).2
    have d := ((testModel 8 e h).mp (p 8 (by decide))).2
    have u7 : 7 ∣ e := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 7 12)
      (dvd_trans (by decide : 7 ∣ 42) a)
    have u5 : 5 ∣ e := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 5 12)
      (dvd_trans (by decide : 5 ∣ 20) b)
    have u3 : 3 ∣ e := by
      have l := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 6)
        (show 6*3 ∣ 6*(2*e) by rw [← Nat.mul_assoc]; exact c)
      exact Nat.Coprime.dvd_of_dvd_mul_left (by decide) l
    have u2 : 2 ∣ e := by
      have l := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4)
        (show 4*2 ∣ 4*(3*e) by rw [← Nat.mul_assoc]; exact d)
      exact Nat.Coprime.dvd_of_dvd_mul_left (by decide) l
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 6 35)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) u2 u3)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) u5 u7)
  · intro q d hd
    apply (testModel _ _ h).mpr
    refine ⟨hd,?_⟩
    simp only [sizes,List.mem_cons,List.not_mem_nil,or_false] at hd
    apply dvd_trans _ (Nat.mul_dvd_mul (dvd_refl 12) q)
    rcases hd with h|h|h|h|h|h|h|h|h|h|h <;> subst d <;> decide

theorem noPair (e f : ℕ) (he : 0 < e) (hf : 0 < f) (e7 : e ≤ 7) (f7 : f ≤ 7) :
    ¬ (∀ d ∈ sizes, Eligible d e ∨ Eligible d f) := by
  intro p
  have hd (d : ℕ) (h : d ∈ sizes) : d ∣ 12*e ∨ d ∣ 12*f :=
    (p d h).imp (fun w => ((testModel d e he).mp w).2)
      (fun w => ((testModel d f hf).mp w).2)
  have a := hd 42 (by decide)
  have b := hd 20 (by decide)
  have c := hd 18 (by decide)
  omega

end HiggsPower
