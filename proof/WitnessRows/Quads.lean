module

public import WitnessRows.Heavy

@[expose] public section
namespace MultiplicationBudget.WitnessRows
open Finset
noncomputable section

open scoped Pointwise
variable {A D C : Finset ℤ} {x y d : ℤ} {M R N : ℕ}

abbrev Quad := (ℤ × ℤ) × (ℤ × ℤ)
def quads (A D : Finset ℤ) :=
  ((A ×ˢ A) ×ˢ (D ×ˢ D)).filter fun w => w.1.1+w.2.1 = w.1.2+w.2.2
def total (w : Quad) := w.1.1+w.2.1
def crossed (w : Quad) := w.1.1-w.2.2

variable {w : Quad}

lemma quad_mem : w ∈ quads A D ↔ w.1.1 ∈ A ∧ w.1.2 ∈ A ∧
    w.2.1 ∈ D ∧ w.2.2 ∈ D ∧ w.1.1+w.2.1 = w.1.2+w.2.2 := by
  simp only [quads,mem_filter,mem_product,and_assoc]

lemma total_mem (h : w ∈ quads A D) : total w ∈ A+D := by
  obtain ⟨ha,_,hd,_,_⟩ := quad_mem.mp h
  exact mem_add.mpr ⟨_,ha,_,hd,rfl⟩

lemma crossed_mem (h : w ∈ quads A D) : crossed w ∈ A+(-D) := by
  obtain ⟨ha,_,_,he,_⟩ := quad_mem.mp h
  exact mem_add.mpr ⟨_,ha,_,mem_neg.mpr ⟨_,he,rfl⟩,(sub_eq_add_neg ..).symm⟩

lemma total_count (A D : Finset ℤ) (x : ℤ) :
    ((quads A D).filter fun w => total w = x).card ≤ (row A D x).card^2 := by
  rw [sq,←card_product]
  apply card_le_card_of_injOn Prod.snd
  · intro w hw
    obtain ⟨mem,eq⟩ := mem_filter.mp hw
    obtain ⟨ha,hb,hd,he,sum⟩ := quad_mem.mp mem
    unfold total at eq
    exact mem_product.mpr ⟨row_mem.mpr ⟨hd,by rw [show x-w.2.1 = w.1.1 by omega];exact ha⟩,
      row_mem.mpr ⟨he,by rw [show x-w.2.2 = w.1.2 by omega];exact hb⟩⟩
  rintro ⟨⟨a,b⟩,d,e⟩ h₁ ⟨⟨c,f⟩,g,z⟩ h₂ eq
  obtain ⟨h₁,hx⟩ := mem_filter.mp h₁
  obtain ⟨h₂,hy⟩ := mem_filter.mp h₂
  obtain ⟨_,_,_,_,hs⟩ := quad_mem.mp h₁
  obtain ⟨_,_,_,_,ht⟩ := quad_mem.mp h₂
  simp only [total,Prod.mk.injEq] at hx hy hs ht eq ⊢
  refine ⟨⟨by omega,by omega⟩,by omega,by omega⟩

lemma crossed_count (A D : Finset ℤ) (x : ℤ) :
    ((quads A D).filter fun w => crossed w = x).card ≤ (row A (-D) x).card^2 := by
  rw [sq,←card_product]
  apply card_le_card_of_injOn (fun w => (-w.2.2,-w.2.1))
  · intro w hw
    obtain ⟨mem,eq⟩ := mem_filter.mp hw
    obtain ⟨ha,hb,hd,he,sum⟩ := quad_mem.mp mem
    unfold crossed at eq
    exact mem_product.mpr
      ⟨row_mem.mpr ⟨mem_neg.mpr ⟨_,he,rfl⟩,by rw [show x- -w.2.2 = w.1.1 by omega];exact ha⟩,
       row_mem.mpr ⟨mem_neg.mpr ⟨_,hd,rfl⟩,by rw [show x- -w.2.1 = w.1.2 by omega];exact hb⟩⟩
  rintro ⟨⟨a,b⟩,d,e⟩ h₁ ⟨⟨c,f⟩,g,z⟩ h₂ eq
  obtain ⟨h₁,hx⟩ := mem_filter.mp h₁
  obtain ⟨h₂,hy⟩ := mem_filter.mp h₂
  obtain ⟨_,_,_,_,hs⟩ := quad_mem.mp h₁
  obtain ⟨_,_,_,_,ht⟩ := quad_mem.mp h₂
  simp only [crossed,Prod.mk.injEq] at hx hy hs ht eq ⊢
  refine ⟨⟨by omega,by omega⟩,by omega,by omega⟩

lemma same_count (A D : Finset ℤ) :
    ((quads A D).filter fun w => w.2.1 = w.2.2).card ≤ A.card*D.card := by
  rw [←card_product]
  apply card_le_card_of_injOn (fun w => (w.1.1,w.2.1))
  · intro w hw
    obtain ⟨ha,_,hd,_⟩ := quad_mem.mp (mem_filter.mp hw).1
    exact mem_product.mpr ⟨ha,hd⟩
  rintro ⟨⟨a,b⟩,d,e⟩ h₁ ⟨⟨c,f⟩,g,z⟩ h₂ eq
  simp only [Finset.mem_coe,mem_filter,quad_mem,Prod.mk.injEq] at *
  refine ⟨⟨by omega,by omega⟩,by omega,by omega⟩

end
end MultiplicationBudget.WitnessRows
