module

public import RankCompetition.NR01.GaleTenBearings

/-!
# Two distinct double transfers on a triple are impossible
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten

open Slice Gon

namespace Forty

variable {a b c d i j k l p q r s : Fin 40}

open RankCompetition.NR01.Transfer Scene

theorem double_of_steps (h : Chain a b i j) (g : Chain a c i k) (f : Chain b c j k)
    (hi : i = a+1) (hj : b = j+1)
    (he : chordDet (root a) (root i) (root b) (root j) (root c) (root k) = 0) :
    4 ≤ (b-a).val ∧ (b-a).val < (c-a).val ∧ double (b-a).val (c-b).val := by
  let D : Chart := ⟨a,false⟩
  have val (x : Fin 40) : D x = x-a := rfl
  have h₀ : D a = 0 := D.zero
  have h₁ : D i = 1 := by rw [val,hi];abel
  have h₂ : D b = D j+1 := by rw [val,val,hj];abel
  have h' := h.map D
  have g' := g.map D
  rw [h₀,h₁] at h' g'
  obtain ⟨hv,hw,hl,hq⟩ := double_order h' g' (f.map D) h₂
  have hc : (D b).val + (c-b).val = (D c).val := by
    rw [show c-b=D c-D b by rw [val,val];abel,Chart.delta,ite_eq_left hl.le]
    omega
  have hd := D.det he
  simp only [root_power,h₀,h₁,Fin.val_zero,show (1:Fin 40).val=1 by rfl,hq,← hc] at hd
  change 4 ≤ (D b).val ∧ (D b).val < (D c).val ∧ double (D b).val (c-b).val
  refine ⟨by omega,hl,List.any_eq_true.mpr ⟨(D k).val,List.mem_range.mpr (by omega),?_⟩⟩
  rw [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨by omega,valid _ _ _ _ _ _ hd⟩

theorem alternate_steps (h : Chain a b i j) (g : Chain a c i k) (f : Chain b c j k)
    (hi : i = a+1) (hj : b = j+1)
    (he : chordDet (root a) (root i) (root b) (root j) (root c) (root k) = 0)
    (h' : Chain b c p q) (g' : Chain b a p r) (f' : Chain c a q r)
    (hp : p = b+1) (hq : c = q+1)
    (he' : chordDet (root b) (root p) (root c) (root q) (root a) (root r) = 0)
    (hgap : ¬nextTo c a) : False := by
  obtain ⟨ha,ho,hh⟩ := double_of_steps h g f hi hj he
  obtain ⟨hb,_,hh'⟩ := double_of_steps h' g' f' hp hq he'
  have hc : (b-a).val + (c-b).val = (c-a).val := by
    rw [show c-b = c-a-(b-a) by abel,Chart.delta (b-a) (c-a),ite_eq_left ho.le]
    omega
  have hx : (a-c).val = 40-(b-a).val-(c-b).val := by
    rw [show a-c = -(c-a) by abel,Fin.val_neg']
    omega
  have hg : 2 ≤ (a-c).val := by
    by_contra! e
    have ht : (a-c).val = 1 := by omega
    have ht' : a-c=1 := Fin.ext ht
    exact hgap (.inl (by rw [sub_eq_iff_eq_add.mp ht',add_comm]))
  rw [hx] at hh'
  exact no_two_gaps ha hb (by omega) hh hh'

end Forty

end RankCompetition.NR01.Odd.Ten
