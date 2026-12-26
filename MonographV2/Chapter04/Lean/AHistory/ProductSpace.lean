module

public import AHistory.Products

/-! The space of all two-input products from a single octic register. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

def mid (b : ℝ) (H : ℝ[X]) : Space ℝ where
  carrier := {p | ∃ L ∈ E₂ b, p-H*L ∈ thin b}
  zero_mem' := ⟨0,(E₂ b).zero_mem,by simp⟩
  add_mem' := by
    rintro p q ⟨l,hl,hp⟩ ⟨r,hr,hq⟩
    refine ⟨l+r,(E₂ b).add_mem hl hr,?_⟩
    rw [mul_add,add_sub_add_comm]
    exact (thin b).add_mem hp hq
  smul_mem' := by
    rintro c p ⟨l,hl,hp⟩
    refine ⟨c • l,(E₂ b).smul_mem _ hl,?_⟩
    rw [mul_smul_comm,← smul_sub]
    exact (thin b).smul_mem _ hp

def upper (b : ℝ) (H : ℝ[X]) := addRow (mid b H) (H^2)

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

lemma thin_le (b : ℝ) (H : ℝ[X]) : thin b ≤ mid b H := by
  intro p h
  exact ⟨0,(E₂ b).zero_mem,by simpa⟩

lemma Tower.mid_cap (t : Tower V b H) : Cap (mid b H) 12 := by
  rintro p ⟨x,hx,hp⟩
  have ht := (thin_iff.mp hp).1
  have he := (E₂_cap b _ hx)
  have hd := t.degree
  rw [← sub_add_cancel p (H*x)]
  exact (natDegree_add_le ..).trans (max_le (by omega) (natDegree_mul_le.trans (by omega)))

lemma Tower.base_le (t : Tower V b H) : V ≤ upper b H :=
  (t.thin.trans (thin_le _ _)).trans le_sup_left

lemma Tower.product_le (t : Tower V b H) (hp : p ∈ V) (hq : q ∈ V) :
    p*q ∈ upper b H := by
  rw [t.eq] at hp hq
  obtain ⟨x,hx,c,rfl⟩ := splitRow hp
  obtain ⟨y,hy,d,rfl⟩ := splitRow hq
  have hm : x*y+H*(d • x+c • y) ∈ mid b H :=
    ⟨_,(E₂ b).add_mem ((E₂ b).smul_mem d hx) ((E₂ b).smul_mem c hy),
      by rw [add_sub_cancel_right];exact thin_mul hx hy⟩
  rw [show (x+c • H)*(y+d • H) = x*y+H*(d • x+c • y)+(c*d) • H^2 by
    simp only [smul_eq_C_mul,map_mul]; ring]
  exact (addRow _ _).add_mem (oldRow hm) ((addRow _ _).smul_mem _ (newRow _ _))

end
end MultiplicationBudget.ABCCommon
