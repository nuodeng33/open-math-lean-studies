import NineEdges

namespace NineTable

open Finset

/-- The input can be the number selected after replicating the components of
each type to a common denominator. -/
def Closed (x : V → V → ℤ) : Prop :=
  (∀ j e, x (src e) j ≤ x (dst e) j) ∧ (∀ i e, x i (dst e) ≤ x i (src e))

def flowCost (f : Edge → ℤ) (u : V → ℤ) : ℤ := ∑ i, div8 f i * u i

theorem weakCut (f : Edge → ℤ) (u : V → ℤ)
    (pos : ∀ e, 0 < f e) (cl : ∀ e, u (src e) ≤ u (dst e)) :
    flowCost f u ≤ 0 := by
  rw [flowCost,incidence]
  exact sum_nonpos (fun e _ =>
    mul_nonpos_of_nonneg_of_nonpos (pos e).le (sub_nonpos.mpr (cl e)))

theorem zeroCut (f : Edge → ℤ) (u : V → ℤ)
    (pos : ∀ e, 0 < f e) (cl : ∀ e, u (src e) ≤ u (dst e)) (hx : flowCost f u = 0) :
    ∀ i, u i = u 0 := by
  rw [flowCost,incidence] at hx
  have h := (sum_eq_zero_iff_of_nonpos (fun e (_ : e ∈ univ) =>
    mul_nonpos_of_nonneg_of_nonpos (pos e).le (sub_nonpos.mpr (cl e)))).mp hx
  apply connect
  intro e
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h e (mem_univ e))).resolve_left (pos e).ne')

def total (score x : V → V → ℤ) := ∑ i, ∑ j, score i j * x i j

def net (f g : V → Edge → ℤ) (i j : V) : ℤ := div8 (f j) i - div8 (g i) j

theorem netFormula (f g : V → Edge → ℤ) (x : V → V → ℤ) :
    total (net f g) x =
      (∑ j, flowCost (f j) fun i => x i j) + ∑ i, flowCost (g i) fun j => -x i j := by
  simp only [total, net, flowCost, sub_mul, sum_sub_distrib, mul_neg, sum_neg_distrib]
  rw [sum_comm,sub_eq_add_neg]

theorem strictCut (f g : V → Edge → ℤ) (x : V → V → ℤ)
    (hf : ∀ j e, 0 < f j e) (hg : ∀ i e, 0 < g i e)
    (cl : Closed x) (different : ∃ i j, x i j ≠ x 0 0) :
    total (net f g) x < 0 := by
  have hu (j : V) := weakCut (f j) (fun i => x i j) (hf j) (cl.1 j)
  have hh (i : V) (e : Edge) : -x i (src e) ≤ -x i (dst e) := neg_le_neg (cl.2 i e)
  have hv (i : V) := weakCut (g i) (fun j => -x i j) (hg i) (hh i)
  have ha := sum_nonpos (s := univ) (fun j _ => hu j)
  have hb := sum_nonpos (s := univ) (fun i _ => hv i)
  rw [netFormula]
  by_contra! h
  have ha' : (∑ j, flowCost (f j) fun i => x i j) = 0 := by omega
  have hb' : (∑ i, flowCost (g i) fun j => -x i j) = 0 := by omega
  obtain ⟨i,j,hij⟩ := different
  have z₁ := (sum_eq_zero_iff_of_nonpos (fun j _ => hu j)).mp ha' j (mem_univ j)
  have z₂ := (sum_eq_zero_iff_of_nonpos (fun i _ => hv i)).mp hb' 0 (mem_univ 0)
  have e₁ := zeroCut (f j) (fun i => x i j) (hf j) (cl.1 j) z₁ i
  have e₂ := zeroCut (g 0) (fun j => -x 0 j) (hg 0) (hh 0) z₂ j
  exact hij (e₁.trans (neg_inj.mp e₂))

end NineTable
