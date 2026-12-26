module

public import RankCompetition.NR01.TransferArcRatio
public import RankCompetition.NR01.TransferOddValues

/-! Along alternating paths of tight cells of a single term,
the conjugate value of a positive product is forced. Excluding
antipodal edges, an odd path forces a negative conjugate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.OddPower

variable {n : ℕ} {i j : Fin n} {a b c d : ℝ}

lemma transformed (ho : Odd n) (i j : Fin n) :
    Rel n 2 (slack n i j) (-2*slack n i j*companion n i j) := by
  have hh := ((entry_center ho).square ho.pos).sub ((entry_value ho i j).square ho.pos)
  convert hh using 1
  · unfold value;ring
  unfold value companion doubled
  ring

lemma Rel.sum {I : Type*} {k : ℕ} (S : Finset I) {u v : I → ℝ}
    (h : ∀ i ∈ S, Rel n k (u i) (v i)) :
    Rel n k (∑ i ∈ S, u i) (∑ i ∈ S, v i) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty,sum_empty]
    exact ⟨0,1,by simp,by simp,by simp⟩
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

def Negative (n : ℕ) (x : ℝ) := ∃ y : ℝ, y < 0 ∧ Rel n 2 x y

lemma Negative.extend (h : Negative n (a*b)) (g : Negative n (c*b)) (t : Negative n (c*d)) :
    Negative n (a*d) := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨y,hy,g⟩ := g
  obtain ⟨z,hz,t⟩ := t
  refine ⟨x*z/y,div_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hx hz) hy,Rel.cancel ?_ g hy.ne⟩
  rw [div_mul_cancel₀ _ hy.ne,show a*d*(c*b)=a*b*(c*d) by ring]
  exact h.mul t

inductive Linked (u v : Fin n → ℝ) : Fin n → Fin n → Prop
  | tight {i j : Fin n} (hp : 0 < slack n i j) (hc : 0 < companion n i j)
      (he : u i * v j = slack n i j) : Linked u v i j
  | extend {i j a b : Fin n} (h : Linked u v i b) (g : Linked u v a b) (t : Linked u v a j) :
      Linked u v i j

theorem Linked.negative (ho : Odd n) {u v : Fin n → ℝ} (h : Linked u v i j) :
    Negative n (u i*v j) := by
  induction h with
  | tight hp hc he =>
    rw [he]
    exact ⟨_,mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hp) hc,transformed ho _ _⟩
  | extend _ _ _ ih ig it => exact ih.extend ig it

lemma negative_missing {I : Type*} [Fintype I] (ho : Odd n)
    (f : I → ℝ) (hf : ∀ k, 0 ≤ f k)
    (he : slack n i j = ∑ k, f k) (hs : 0 < slack n i j)
    (hc : companion n i j ≤ 0) : ∃ k, 0 < f k ∧ ¬Negative n (f k) := by
  by_contra! hh
  let S := univ.filter fun k => 0 < f k
  have hs' : slack n i j = ∑ k ∈ S, f k := by
    rw [he]
    symm
    exact sum_subset (filter_subset _ _) fun k hk h =>
      le_antisymm (le_of_not_gt (fun h' => h (mem_filter.mpr ⟨hk,h'⟩))) (hf k)
  have hn : S.Nonempty := by
    by_contra! he'
    rw [he',sum_empty] at hs'
    exact hs.ne' hs'
  have hm (k) (hk : k ∈ S) : ∃ t : ℝ, t < 0 ∧ Rel n 2 (f k) t :=
    hh k (mem_filter.mp hk).2
  choose! v hv ht using hm
  have hu := (transformed ho i j).transfer (Rel.sum S ht) ho.pos
    (Nat.coprime_two_left.mpr ho) hs'
  exact (sum_neg (fun k hk => hv k hk) hn).not_ge
    (hu ▸ mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (by norm_num) hs.le) hc)

end RankCompetition.NR01.Transfer.OddPower
