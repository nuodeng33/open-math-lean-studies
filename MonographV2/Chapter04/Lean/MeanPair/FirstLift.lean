module

public import MeanPair.Fourth

/-! MEAN-PAIR. A certified prescribed prefix with the actual degree of each input of the last two products. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon
noncomputable section

def via (m n : ℕ) (H M D : ℝ[X]) : Prop :=
  Centered 8 H ∧ Fourth H D ∧
  ∃ f ∈ addRow (addRow E H) D, ∃ g ∈ addRow (addRow E H) D,
    f.natDegree = m ∧ g.natDegree = n ∧ M ∈ addRow (addRow (addRow E H) D) (f*g)

def route (m n : ℕ) (M D : ℝ[X]) := ∃ H, via m n H M D

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

variable {a b d e u v w z μ : ℝ} {H Y r f g P Q : ℝ[X]}

lemma route.fifth (h : route m n M D) : Fifth m n M D := by
  obtain ⟨H,hh,hd,hw⟩ := h
  exact ⟨H,hh,hd.grow hh,hw⟩

lemma route.pair (h : route m n M D) : Pair M D := h.fifth.pair

def firstTarget (D r : ℝ[X]) (a b μ : ℝ) := D*(quart a b+C μ)+r

lemma first_shape (hd : Centered 12 D) (hr : r.natDegree ≤ 10) (a b μ : ℝ) :
    Centered 16 (firstTarget D r a b μ) := by
  have h : Centered 4 (quart a b+C μ) :=
    (quart_center a b).plus (by rw [natDegree_C];decide)
  refine Centered.plus (n:=16) (p:=D*(quart a b+C μ)) ?_
    (hr.trans_lt (by decide))
  refine ⟨hd.toTop.mul h.toTop,?_⟩
  exact (hd.toTop.second h.toTop (by decide) (by decide)).trans
    (by rw [hd.center,h.center,add_zero])

lemma first_lift (hd : Centered 12 D) (hh : Centered 8 H) (hc : Fourth H D)
    (ha : residue H a b ≠ 0)
    (hy : (r-C z*(H*quart a b-D)).natDegree ≤ 8)
    (h₇ : (r-C z*(H*quart a b-D)).coeff 7 = 0) (μ : ℝ) :
    via 12 4 H (firstTarget D r a b μ) D := by
  let V := addRow (addRow E H) D
  obtain ⟨g,hg,low⟩ := lower_solve hh.toTop.monic hh.toTop.degree hh.center ha hy h₇
  have hmem : C z*H+g ∈ addRow E H :=
    (addRow E H).add_mem (cMul _ (newRow _ _)) (oldRow hg)
  let f := D+(C z*H+g)
  have cap : (C z*H+g).natDegree ≤ 8 :=
    (three hh.toTop.monic hh.toTop.degree hh.center).cap _ hmem
  have hD : D ∈ V := newRow _ _
  have hf : f ∈ V := V.add_mem hD (oldRow hmem)
  refine ⟨hh,hc,f,hf,quart a b,oldRow (oldRow (quartE _ _)),
    (hd.toTop.plus (cap.trans_lt (by decide))).degree,(quart_center _ _).toTop.degree,?_⟩
  have eq : firstTarget D r a b μ = f*quart a b + (C (μ-z)*D+
      (r-C z*(H*quart a b-D)-g*quart a b)) := by
    rw [firstTarget,map_sub]
    unfold f
    ring
  rw [eq]
  exact (addRow V _).add_mem (newRow _ _)
    (oldRow (V.add_mem (cMul _ hD) (oldRow low)))

end
end MultiplicationBudget.MeanPair
