import KSFinalHdTower

namespace KSFinal
namespace OneDet

variable {R : Type*} [CommRing R]
variable {d : ℕ}

/-- A monic recurrence of degree d valid simultaneously at every row
modulo the principal ideal (a). Setting a=0 means exact equality. -/
def Fits (h : ℕ → R) (d : ℕ) (a : R) :=
  ∃ q : Fin (d+1) → R, q (Fin.last d) = 1 ∧ ∀ i, a ∣ read h q i

theorem enlarge (h : ℕ → R) (a : R) (hf : Fits h d a) : Fits h (d+1) a := by
  obtain ⟨q,hq,hr⟩ := hf
  refine ⟨Fin.cons 0 q, ?_, ?_⟩
  · rw [show Fin.last (d+1) = (Fin.last d).succ by rfl, Fin.cons_succ]
    exact hq
  · intro i
    have he : read h (d := d+1) (Fin.cons 0 q) i = read h q (i+1) := by
      rw [read, read, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add, Fin.val_succ]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [show i + (j.val+1) = i+1+j.val by omega]
    rw [he]
    exact hr _

theorem monic_test (h : ℕ → R) (q : Fin (d+1) → R)
    (hz : ∀ i, i < d → read h q i = 0) (a : R) (hf : Fits h d a) :
    a ∣ read h q d := by
  obtain ⟨u,hu,hr⟩ := hf
  have he := exchange h q u 0
  simp only [zero_add] at he
  have hh : a ∣ ∑ j, q j * read h u j.val :=
    Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_right (hr j.val) _)
  rw [he, Fin.sum_univ_castSucc, Fin.val_last, hu, one_mul] at hh
  have hl (j : Fin d) : read h q j.castSucc.val = 0 := hz j.val j.isLt
  simpa only [hl, mul_zero, Finset.sum_const_zero, zero_add] using hh

variable [Algebra ℚ R] [IsDomain R]

theorem at_live (D : Derivation ℚ R R) (hp : Preserves D) (h : ℕ → R)
    (hd : TaylorRule D h) (d : ℕ) (hz : leading h d ≠ 0) (a : R) :
    Fits h d a ↔ leading h d * a ∣ leading h (d+1) := by
  obtain ⟨q,hq,he,hv⟩ := normalise h (principal D hp h hd d) hz
  rw [hv, mul_dvd_mul_iff_left hz]
  exact ⟨monic_test h q he a, fun ha =>
    ⟨q,hq,fun i => ha.trans (propagate D hp h hd q hq he i).1⟩⟩

end OneDet
end KSFinal
