module

public import TensorFrontiers.TR19.Effective.Dispatch

/-! The slicing bound matches the integral witness in 200 of the 210
nondecreasing four-mode formats with dimensions from two to eight. -/

@[expose] public section
set_option autoImplicit false

namespace TensorFrontiers.TR19.Xor

/-- The ten strict inequalities between the XOR mass and the single-mode
slicing bound. No claim of optimality of either bound is made by this test. -/
def strictBoxes : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2,3,5,7), (3,3,5,6), (3,3,5,7), (3,3,6,6), (3,3,6,7),
   (5,5,5,5), (5,5,5,6), (5,5,5,7), (5,5,6,6), (5,5,6,7)]

variable {a b c d : ℕ}

/-- A small natural-number evaluator for the finite comparison. -/
private def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => total f n + f n

private theorem total_eq (f : ℕ → ℕ) (m : ℕ) :
    total f m = ∑ i : Fin m, f i.val := by
  induction m with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Fin.sum_univ_castSucc]; rfl

private def tails (b c d k : ℕ) :=
  total (fun j => total (fun l =>
    if (((k ^^^ j) % 8) ^^^ l) % 8 < d then 1 else 0) c) b

private def calc4 (a b c d : ℕ) := total (fun i => tails b c d (i % 8)) a
private def calc3 (b c d : ℕ) := total (fun i => total
  (fun j => if i ^^^ j < d then 1 else 0) c) b

private theorem one_eq (d : ℕ) (hd : d ≤ 8) (k : Fin 8) :
    (∑ l : Fin d, if source k l.val = 0 then 1 else 0) =
      if k.val < d then 1 else 0 := by
  have aux : ∀ i : Fin 9, ∀ j : Fin 8,
      (∑ l : Fin i.val, if source j l.val = 0 then 1 else 0) =
        if j.val < i.val then 1 else 0 := by decide +kernel
  exact aux ⟨d,by omega⟩ k

private theorem calc4_eq (a b c d : ℕ) (hd : d ≤ 8) :
    counts 4 ![a,b,c,d] 0 = calc4 a b c d := by
  unfold calc4 tails
  simp_rw [total_eq,counts_succ]
  change (∑ i : Fin a, ∑ j : Fin b, ∑ k : Fin c, ∑ l : Fin d,
    counts 0 ![] (source (source (source (source 0 i.val) j.val) k.val) l.val)) = _
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp_rw [counts_zero]
  rw [one_eq d hd]
  simp only [source,Fin.val_zero,Nat.zero_xor]

private theorem calc3_eq (b c d : ℕ) : Small.score b c d = calc3 b c d := by
  simp only [Small.score,calc3,total_eq]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 12000000 in
private theorem finite_check : ∀ x y z t : Fin 9,
    2 ≤ x.val → x ≤ y → y ≤ z → z ≤ t →
    (if (x.val,y.val,z.val,t.val) ∈ strictBoxes then
      calc4 x.val y.val z.val t.val < x.val * calc3 y.val z.val t.val
    else
      calc4 x.val y.val z.val t.val = x.val * calc3 y.val z.val t.val) := by
  decide +kernel

theorem count_four (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 8) :
    if (a,b,c,d) ∈ strictBoxes then counts 4 ![a,b,c,d] 0 < a * Small.score b c d
    else counts 4 ![a,b,c,d] 0 = a * Small.score b c d := by
  rw [calc4_eq a b c d hd, calc3_eq]
  exact finite_check ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ ha hab hbc hcd

/-- A four-way ratio determined from its three-way tail. -/
theorem exact_four (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hd : d ≤ 8)
    (h : (a,b,c,d) ∉ strictBoxes) :
    tau ![a,b,c,d] = 1 / Real.sqrt ((a * Small.score b c d : ℕ) : ℝ) := by
  have hp : ∀ i, 2 ≤ ![a,b,c,d] i := by
    intro i
    fin_cases i <;> simp <;> omega
  have hu : ∀ i, ![a,b,c,d] i ≤ 8 := by
    intro i
    fin_cases i <;> simp <;> omega
  have ht : Effective.reciprocal ![b,c,d] (Small.score b c d) :=
    ⟨Small.score_pos (by omega) (by omega) (by omega),
      Small.exact_xor (by omega) hbc hcd (.inr hd)⟩
  have he := count_four ha hab hbc hcd hd
  simp only [h, ↓reduceIte] at he
  exact (Effective.xor_extension hp hu ht he).2

end TensorFrontiers.TR19.Xor
