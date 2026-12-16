import MAISO4Packing

/-! # Uniform compactness and active-event inequalities at the q²/3 threshold -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

structure Low (q : ℝ) (W : W3) (b : X3) : Prop where
  pos : 0 < q
  tiny : q ≤ 1/4096
  small : tiedRisk (1-q) W b ≤ q^2/3

variable {q : ℝ} {W : W3} {b : X3}

theorem third {i j : Fin 3} (h : i ≠ j) : ∃ k, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

theorem Low.one (h : Low q W b) (i j : Fin 3) (hij : i ≠ j) :
    U (G W i i) (b i) ≤ 2*q ∧ H (G W i j) (b i) ≤ 2*q := by
  obtain ⟨k,hik,hjk⟩ := third hij
  have hq := h.pos
  have hq' : q ≤ 1 := by linarith [h.tiny]
  have hs : 0 ≤ 1-q := sub_nonneg.mpr hq'
  have hr : row (1-q) W b i ≤ q^2/3 :=
    le_trans (Finset.single_le_sum (f := row (1-q) W b)
      (fun j _ => row_nonneg W b j) (Finset.mem_univ i)) h.small
  rw [row_L hq.le hq' _ _ i j k hij hik hjk] at hr
  have hh := (row_events hq.le hq' _ _ _ _).trans hr
  have hv := mul_nonneg (mul_nonneg (sq_nonneg q) hs)
    (add_nonneg (V_nonneg (G W i i) (G W i j) (b i)) (V_nonneg (G W i i) (G W i k) (b i)))
  have htt : U (G W i i) (b i) + H (G W i j) (b i) + H (G W i k) (b i) ≤ 2*q := by
    apply le_of_mul_le_mul_left _ (show 0 < q*(1-q)^2 by
      have : 0 < 1-q := by linarith [h.tiny]
      positivity)
    linarith only [hh,hv,mul_le_mul_of_nonneg_left
      (show (1:ℝ)/4 ≤ (1-q)^2 by nlinarith [h.tiny]) (sq_nonneg q),sq_nonneg q]
  constructor <;> linarith only [htt,H_nonneg (G W i j) (b i),
    H_nonneg (G W i k) (b i),U_nonneg (G W i i) (b i)]

theorem Low.tight (h : Low q W b) (i : Fin 3) :
    (G W i i-1)^2+(b i)^2 ≤ 512*q := by
  obtain ⟨j,hij⟩ := exists_ne i
  have hu := (h.one i j hij.symm).1
  linarith only [hu,U_tiny (G_nonneg W i) (by linarith only [hu,h.tiny] :
    U (G W i i) (b i) < 1/24)]

theorem Low.box (h : Low q W b) :
    ((W,b) : Params 2 3) ∈ Icc (fun _ _ => (-2:ℝ),fun _ => (-1:ℝ))
         (fun _ _ => (2:ℝ),fun _ => (1:ℝ)) := by
  have h₁ (r : Fin 2) (i : Fin 3) : |W r i| ≤ 2 := by
    have hp : W r i * W r i ≤ G W i i :=
      Finset.single_le_sum (f := fun k => W k i*W k i)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ r)
    have ha : G W i i ≤ 2 := by nlinarith only [h.tight i,h.tiny,sq_nonneg (b i)]
    rw [abs_le]
    constructor <;> nlinarith
  have h₂ (i : Fin 3) : |b i| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [h.tight i,h.tiny,sq_nonneg (G W i i-1)]
  exact ⟨⟨fun r i => (abs_le.mp (h₁ r i)).1,fun i => (abs_le.mp (h₂ i)).1⟩,
    ⟨fun r i => (abs_le.mp (h₁ r i)).2,fun i => (abs_le.mp (h₂ i)).2⟩⟩

def pairCost (W : W3) (b : X3) (i j k : Fin 3) :=
    V (G W i i) (G W i j) (b i) + V (G W i i) (G W i k) (b i)
def doubleCost (W : W3) (b : X3) :=
    pairCost W b 0 1 2 + pairCost W b 1 0 2 + pairCost W b 2 0 1

theorem Low.two (h : Low q W b) :
    (1-q)*doubleCost W b ≤ 1/3 := by
  have hq := h.pos
  have hq' : q ≤ 1 := by linarith [h.tiny]
  have hr (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      q^2*(1-q)*pairCost W b i j k ≤ row (1-q) W b i := by
    rw [row_L hq.le hq' W b i j k ij ik jk]
    refine le_trans ?_ (row_events hq.le hq' _ _ _ _)
    exact le_add_of_nonneg_left (mul_nonneg (by positivity)
      (add_nonneg (add_nonneg (U_nonneg ..) (H_nonneg ..)) (H_nonneg ..)))
  have he := h.small
  rw [tied_total,Fin.sum_univ_three] at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hq)
  unfold doubleCost
  linarith only [he,hr 0 1 2 (by decide) (by decide) (by decide),
    hr 1 0 2 (by decide) (by decide) (by decide),hr 2 0 1 (by decide) (by decide) (by decide)]

#print axioms Low.one
#print axioms Low.box
#print axioms Low.two

end
end MAIS.O4.Endpoint
