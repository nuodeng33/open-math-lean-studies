import KSFinalDyFirst

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Eight


def column (u v : ℤ) : Table := fun _ => ![u,v,0]

theorem character (u v : ℤ) (h : |u|+|v|=1) :
    omitted (column u v) ∧ degree (column u v)=3 := by
  have hv : valid (column u v) := by
    simp [valid,U,V,column];constructor <;> ring
  have hp := (conditions _).mpr hv
  have hm : column u v∉generated := by
    rw [exact_eight _ hp]
    change ¬ 2∣u+v
    simp only [abs_eq_max_neg] at h
    omega
  have hb : bounded (column u v) := by
    intro i j
    have hs : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide +kernel
    simp only [abs_eq_max_neg] at h
    rcases hs j with rfl|rfl|rfl <;> simp [column] <;> omega
  have ho : omitted (column u v) := ⟨hb,hp.1,hp.2,hm⟩
  refine ⟨ho,?_⟩
  rw [omitted_degree _ ho]
  simp [column]

theorem four (T : Table) :
    omitted T ∧ degree T=3 ↔
      T=column 1 0 ∨ T=column (-1) 0 ∨ T=column 0 1 ∨ T=column 0 (-1) := by
  constructor
  · rintro ⟨h,hd⟩
    have he : T=column (T 0 0) (T 0 1) := by
      funext i
      rw [first_shared T h hd i]
      funext j
      have hs : ∀ j : Fin 3, j=0 ∨ j=1 ∨ j=2 := by decide +kernel
      rcases hs j with rfl|rfl|rfl
      · rfl
      · rfl
      exact no_lower T h hd 0
    have hf := each_odd T h 0
    simp only [abs_eq_max_neg] at hf
    have hg : (T 0 0=1 ∧ T 0 1=0) ∨ (T 0 0= -1 ∧ T 0 1=0) ∨
        (T 0 0=0 ∧ T 0 1=1) ∨ (T 0 0=0 ∧ T 0 1= -1) := by omega
    rcases hg with h|h|h|h <;> rw [h.1,h.2] at he <;> tauto
  rintro (rfl|rfl|rfl|rfl) <;> exact character _ _ (by norm_num)

end Eight

end Dyadic
end
end KSFinal
