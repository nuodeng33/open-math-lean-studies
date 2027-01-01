import LiftWitnessStep

namespace LiftWitness

variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]

def headSeq (x : ℕ → Coeffs H) (i : ℕ) := x (i+2) 0 (i+1)

theorem head_series (a : ℕ → H 0) : headSeq (series a) = a := by
  funext i
  rw [headSeq,series_value]
  simp

theorem series_head (x : ℕ → Coeffs H) (hx : Compatible x) : series (headSeq x) = x := by
  funext l r w
  by_cases hr : r = 0
  · subst r
    rw [series_value]
    by_cases hw : 0 < w ∧ w < l
    · have h : w-1+1 = w := by omega
      rw [ite_eq_left hw,headSeq,h]
      have ha := congrFun (congrFun (hx.2 (w-1+2) l (by omega)) 0) w
      have hb : Present (w-1+2) 0 w := (at_zero _ _).mpr (by omega)
      rw [cut,ite_eq_left hb] at ha
      exact ha.symm
    · have hg : ¬ Present l 0 w := mt (at_zero _ _).mp hw
      simp [hw,hx.1 l 0 w hg]
  · rw [series_high _ _ r (Nat.pos_of_ne_zero hr) w,
      tower_flat hx l r (Nat.pos_of_ne_zero hr) w]

theorem arbitrary_limit (x : ℕ → Coeffs H) : Compatible x ↔ ∃! a, series a = x := by
  constructor
  · intro hx
    refine ⟨headSeq x,series_head x hx,?_⟩
    rintro a rfl
    exact (head_series a).symm
  · rintro ⟨a,rfl,_⟩
    exact compatible_series a

theorem sum_series (a b : ℕ → H 0) : series (a+b) = series a + series b := by
  have h : storeAt (a+b) = storeAt a + storeAt b := by
    funext r w
    by_cases hr : r = 0
    · subst r
      simp [storeAt]
    · simp [storeAt,hr]
  funext l
  exact (congrArg (cut l) h).trans (clip_add l _ _)

end LiftWitness
