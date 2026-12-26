module

public import RankCompetition.NR01.TransferMajority
public import RankCompetition.NR01.TransferPolar

/-! A subset with every live pair present excludes all nonnegative
quadratic extensions of the distance form, even on its own labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer.SpanCuts
open RankCompetition.NR01.Odd Odd.Gon Quadratic

variable {n r : ℕ} {F : Fin n → Fin r → ℝ} {W : Finset (Fin n)}

lemma live_of_mem {x} (hx : x ∈ W) {i} (hi : F x i ≠ 0) :
    i ∈ labels F W := mem_filter.mpr ⟨mem_univ _,x,hx,hi⟩

def Reproduces (F : Fin n → Fin r → ℝ) (Q : Fin r → Fin r → ℝ) :=
  ∀ x y, distance n x y = ∑ i, ∑ j, Q i j * F x i * F y j

lemma DenseSubset.negative (h : DenseSubset F W) (hw : W.card ≠ 4)
    (hp : ∀ x i, 0 ≤ F x i) {Q} (he : Reproduces F Q) :
    ∃ i ∈ labels F W, ∃ j ∈ labels F W, Q i j < 0 := by
  by_contra! hn
  have hh (x) (hx : x ∈ W) (i j) : 0 ≤ Q i j * F x i * F x j := by
    by_cases hi : F x i = 0
    · simp [hi]
    by_cases hj : F x j = 0
    · simp [hj]
    exact mul_nonneg (mul_nonneg (hn i (live_of_mem hx hi) j (live_of_mem hx hj))
      (hp _ _)) (hp _ _)
  have hz (i) (hi : i ∈ labels F W) (j) (hj : j ∈ labels F W) : Q i j = 0 := by
    obtain ⟨x,hx,h₁,h₂⟩ := h.shared hw hi hj
    have hu := (he x x).symm.trans (distance_diag x)
    have ha := (sum_eq_zero_iff_of_nonneg (fun a _ => sum_nonneg (s := univ)
      (fun b _ => hh x hx a b))).mp hu i (mem_univ _)
    have hb := (sum_eq_zero_iff_of_nonneg (fun b _ => hh x hx i b)).mp ha j (mem_univ _)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hb).resolve_right h₂)).resolve_right h₁
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < W.card by have := h.four;omega)
  apply (distance_positive x y hne).ne'
  rw [he]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hi : F x i = 0
  · simp [hi]
  by_cases hj : F y j = 0
  · simp [hj]
  rw [hz i (live_of_mem hx hi) j (live_of_mem hy hj),zero_mul,zero_mul]

variable [NeZero n] {p : Pair n r} {x : LiftVertices p} {e : Fin n → LiftVertices p}

lemma reproduce (h : Visible p e) (hx : deficit p x = 0)
    (a b : Fin r → ℝ) (c : Fin r → Fin r → ℝ)
    (ha : ∀ z : LiftVertices p, ∑ i, a i * z.val i = coordA p x z)
    (hb : ∀ z : LiftVertices p, ∑ i, b i * z.val i = coordB p x z)
    (hc : ∀ z : LiftVertices p, ∀ i, ∑ j, c i j * z.val j = 1) :
    Reproduces (fun j => (e j).val) (interaction a b c) := by
  intro i j
  have hu : relates a c (e i).val (e j).val := fun k _ _ => hc _ k
  have hv : relates a c (e j).val (e i).val := fun k _ _ => hc _ k
  have hh := cross_sum a b c _ _ hu hv
  rw [ha,ha,hb,hb] at hh
  exact (rotated_distance hx (h i) (h j)).trans hh.symm

end RankCompetition.NR01.Transfer.SpanCuts
