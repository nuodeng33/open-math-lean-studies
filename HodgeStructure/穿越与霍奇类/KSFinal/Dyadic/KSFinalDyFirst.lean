import KSFinalDyEight

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Eight


def bounded (T : Table) := ∀ i j, -1≤T i j ∧ T i j≤1

def degree (T : Table) := ∑ i, ∑ j, |T i j|

def omitted (T : Table) :=
  bounded T ∧ physical T false=0 ∧ physical T true=0 ∧ T∉generated

theorem each_odd (T : Table) (h : omitted T) (i : Fin 3) :
    |T i 0| + |T i 1| = 1 := by
  obtain ⟨hb,ht,hs,hm⟩ := h
  rw [exact_eight T ⟨ht,hs⟩] at hm
  have hp := (parity T ((conditions T).mp ⟨ht,hs⟩) i).1
  have h1 := hb i 0
  have h2 := hb i 1
  unfold U at hp
  simp only [abs_eq_max_neg]
  omega

theorem omitted_degree (T : Table) (h : omitted T) :
    degree T=3+∑ i, |T i 2| := by
  have he (i : Fin 3) : ∑ j, |T i j| = 1+|T i 2| := by
    have hh := each_odd T h i
    rw [← hh,add_assoc]
    simp [Fin.sum_univ_succ]
  simp only [degree,he,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  norm_num

theorem first_bound (T : Table) (h : omitted T) : 3≤degree T := by
  rw [omitted_degree T h]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem no_lower (T : Table) (h : omitted T) (hd : degree T=3) (i : Fin 3) :
    T i 2=0 := by
  rw [omitted_degree T h,add_eq_left] at hd
  exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (T j 2))).mp
    hd i (Finset.mem_univ _))

theorem signs (T : Table) (h : omitted T) (hd : degree T=3) (i : Fin 3) :
    (U T i = 1 ∨ U T i= -1) ∧ (V T i = 1 ∨ V T i= -1) := by
  have he := each_odd T h i
  simp only [abs_eq_max_neg] at he
  unfold U V
  rw [no_lower T h hd i]
  omega

theorem first_shared (T : Table) (h : omitted T) (hd : degree T=3) :
    ∀ i, T i=T 0 := by
  have hv := (conditions T).mp ⟨h.2.1,h.2.2.1⟩
  have h0 := signs T h hd 0
  have h1 := signs T h hd 1
  have h2 := signs T h hd 2
  have hs : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide +kernel
  have hw (i : Fin 3) : U T i=U T 0 ∧ V T i=V T 0 := by
    unfold valid at hv
    rcases hs i with rfl|rfl|rfl <;> omega
  intro i
  have hh := hw i
  unfold U V at hh
  have hz := no_lower T h hd i
  have hz' := no_lower T h hd 0
  funext j
  rcases hs j with rfl|rfl|rfl <;> omega

end Eight

end Dyadic
end
end KSFinal
