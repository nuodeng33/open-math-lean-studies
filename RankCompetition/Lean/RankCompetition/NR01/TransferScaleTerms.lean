module

public import RankCompetition.NR01.TransferScalePair

/-! Choose a factorization minimizing the total number
of nonzero coordinates at the given width. Any replacement
of two terms preserving their sum has at least their cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n r : ℕ}

structure Term (n : ℕ) where
  u : Fin n → ℝ
  v : Fin n → ℝ
  un : ∀ i, 0 ≤ u i
  vn : ∀ j, 0 ≤ v j

namespace Term

def nz (u : Fin n → ℝ) := univ.filter (fun i => u i ≠ 0)

def cost (a : Term n) := (nz a.u).card + (nz a.v).card

def val (a : Term n) (i j) := a.u i * a.v j

def Live (a : Term n) := (∃ i, a.u i ≠ 0) ∧ ∃ j, a.v j ≠ 0

def Efficient (a b : Term n) := ∀ c d : Term n,
  (∀ i j, a.val i j + b.val i j = c.val i j + d.val i j) →
    a.cost + b.cost ≤ c.cost + d.cost

def flip (a : Term n) : Term n := ⟨a.v,a.u,a.vn,a.un⟩

lemma Efficient.swap {a b : Term n} (h : Efficient a b) : Efficient b a := by
  intro c d he
  rw [add_comm b.cost]
  exact h c d fun i j => by rw [add_comm];exact he i j

lemma Efficient.flip {a b : Term n} (h : Efficient a b) : Efficient a.flip b.flip := by
  intro c d he
  have hf (a : Term n) : a.flip.cost = a.cost := Nat.add_comm _ _
  have hg (a : Term n) (i j) : a.flip.val i j = a.val j i := mul_comm _ _
  rw [hf,hf,← hf c,← hf d]
  exact h _ _ fun i j => by simpa only [hg] using he j i

end Term

def Gives (X : Fin r → Term n) := ∀ i j,
  ∑ l, (X l).val i j = 2*cos (theta n)*slack n i j

def Sparse (X : Fin r → Term n) := Gives X ∧ ∀ Y : Fin r → Term n,
  Gives Y → ∑ l, (X l).cost ≤ ∑ l, (Y l).cost

lemma sparse_exists (hn : 3 ≤ n) (h : Factors (slack n) r) : ∃ X : Fin r → Term n, Sparse X := by
  obtain ⟨u,v,hu,hv,he⟩ := h
  let X : Fin r → Term n := fun l => ⟨fun i => 2*cos (theta n)*u i l,v l,
    fun i => mul_nonneg (mul_pos (by norm_num) (Odd.Gon.cos_pos hn)).le (hu _ _),hv l⟩
  have hX : Gives X := by
    intro i j
    rw [he,mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  have hm : ∃ t : ℕ, ∃ Y : Fin r → Term n, Gives Y ∧ ∑ l, (Y l).cost = t :=
    ⟨_,X,hX,rfl⟩
  obtain ⟨Y,hY,ht⟩ := Nat.find_spec hm
  exact ⟨Y,hY,fun Z hZ => ht.trans_le (Nat.find_min' hm ⟨Z,hZ,rfl⟩)⟩

lemma pair_sum {M : Type*} [AddCommMonoid M] (f : Fin r → M) {a b : Fin r} (hne : a ≠ b) :
    ∑ l, f l = f a + f b + ∑ l ∈ (univ.erase a).erase b, f l := by
  rw [← add_sum_erase _ f (mem_univ a),
    ← add_sum_erase _ f (mem_erase.mpr ⟨hne.symm,mem_univ b⟩ : b ∈ univ.erase a),add_assoc]

lemma Sparse.efficient {X : Fin r → Term n} (h : Sparse X) {a b : Fin r} (hne : a ≠ b) :
    Term.Efficient (X a) (X b) := by
  intro c d he
  let Y := fun l => if l = a then c else if l = b then d else X l
  have ha : Y a = c := by simp [Y]
  have hb : Y b = d := by simp [Y,hne.symm]
  have hm (l) (hl : l ∈ (univ.erase a).erase b) : Y l = X l :=
    by simp [Y,(mem_erase.mp hl).1,(mem_erase.mp (mem_erase.mp hl).2).1]
  have hy : Gives Y := by
    intro i j
    rw [← h.1 i j,pair_sum (fun l => (Y l).val i j) hne,
      pair_sum (fun l => (X l).val i j) hne,ha,hb,he]
    exact congrArg (_ + ·) (sum_congr rfl fun l hl => by rw [hm l hl])
  have ht := h.2 Y hy
  rw [pair_sum _ hne,pair_sum (fun l => (Y l).cost) hne,ha,hb,
    sum_congr rfl (fun l hl => congrArg Term.cost (hm l hl))] at ht
  exact Nat.le_of_add_le_add_right ht

end RankCompetition.NR01.Transfer.Scale
