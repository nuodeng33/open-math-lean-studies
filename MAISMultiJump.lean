module

public import MAISRightLimit

@[expose] public section

/-! Clipped projections, Theorem 3: simultaneous pairs and an exact anchor.
The two permutations avoid arithmetic casts in coordinate-sensitive sums.
All loss integrals are over the original independent law on Fin m. -/
open MeasureTheory Set Filter
open scoped Topology BigOperators
namespace MAIS.AlignmentFrontier.Jump
noncomputable section

abbrev Col (n r t : ℕ) := Fin n ⊕ Fin r ⊕ Fin r ⊕ Fin t
abbrev Row (n r : ℕ) := Fin n ⊕ Fin r

variable {m k n r t : ℕ}
def enc (e : ℝ) (a : Fin n) : Row n r → Col n r t → ℝ
  | .inl j, .inl i => if j = i then 1 else 0
  | .inr _, .inl i => if a = i then 1 else 0
  | .inr j, .inr (.inl i) => if j = i then e else 0
  | .inr j, .inr (.inr (.inl i)) => if j = i then -e else 0
  | _, _ => 0

def dec (e : ℝ) (a : Fin n) : Col n r t → Row n r → ℝ
  | .inl i, .inl j => if i = j then 1 else 0
  | .inr (.inl _), .inl j => if a = j then -(1/(2*e)) else 0
  | .inr (.inl i), .inr j => if i = j then 1/(2*e) else 0
  | .inr (.inr (.inl _)), .inl j => if a = j then 1/(2*e) else 0
  | .inr (.inr (.inl i)), .inr j => if i = j then -(1/(2*e)) else 0
  | _, _ => 0

def bias (s : ℝ) : Col n r t → ℝ
  | .inl _ => 0
  | .inr (.inl _) => ((1-s)-1)/2
  | .inr (.inr (.inl _)) => ((1-s)+1)/2
  | .inr (.inr (.inr _)) => (1-s)/2

variable (c : Col n r t ≃ Fin m) (w : Row n r ≃ Fin k) (a : Fin n)
def net (s e : ℝ) : Parameters m k :=
  ⟨fun j l => enc e a (w.symm j) (c.symm l),
   fun j => Sum.elim (fun _ => 0) (fun _ => e) (w.symm j),
   fun l j => dec e a (c.symm l) (w.symm j),
   fun l => bias s (c.symm l)⟩

variable {s e δ : ℝ}

theorem net_ok (hδ : 0 < δ) (heδ : 1-δ ≤ anchoredAlignment e) :
    Admissible δ (net c w a s e) := by
  intro b
  obtain ⟨j,rfl⟩ := w.surjective b
  have he' := (le_div_iff₀ (by positivity : (0:ℝ) < 1+2*e^2)).mp heδ
  right
  cases j with
  | inl i =>
    refine ⟨c (.inl i), ?_⟩
    rw [← c.sum_comp (fun l => (net c w a s e).encoder (w (.inl i)) l ^ 2)]
    simp [Fintype.sum_sum_type, net, enc, apply_ite (fun x : ℝ => x^2)]
    linarith
  | inr i =>
    refine ⟨c (.inl a), ?_⟩
    rw [← c.sum_comp (fun l => (net c w a s e).encoder (w (.inr i)) l ^ 2)]
    simp [Fintype.sum_sum_type, net, enc, apply_ite (fun x : ℝ => x^2)]
    linarith

theorem hidden_read (i : Fin n) (x : Fin m → ℝ) :
    hidden (net c w a s e) x (w (.inl i)) = relu (x (c (.inl i))) := by
  rw [hidden, ← c.sum_comp (fun l => (net c w a s e).encoder (w (.inl i)) l * x l)]
  simp [Fintype.sum_sum_type, net, enc, ite_mul]

theorem hidden_pair (i : Fin r) (x : Fin m → ℝ) :
    hidden (net c w a s e) x (w (.inr i)) = anchoredHidden e
      (x (c (.inl a))) (x (c (.inr (.inl i)))) (x (c (.inr (.inr (.inl i))))) := by
  rw [hidden, ← c.sum_comp (fun l => (net c w a s e).encoder (w (.inr i)) l * x l)]
  simp [Fintype.sum_sum_type, net, enc, ite_mul, anchoredHidden]
  congr 1
  ring

theorem read_ok (i : Fin n) {x : Fin m → ℝ} (hx : x ∈ Icc 0 1) :
    reconstruct (net c w a s e) x (c (.inl i)) = x (c (.inl i)) := by
  rw [reconstruct, ← w.sum_comp (fun j => (net c w a s e).decoder (c (.inl i)) j *
    hidden (net c w a s e) x j)]
  simp only [Fintype.sum_sum_type, hidden_read, hidden_pair]
  have hx' : 0 ≤ x (c (.inl i)) := hx.1 _
  simp [net, dec, bias, ite_mul, relu, max_eq_right hx']

theorem missing_ok (i : Fin t) (hs' : s ≤ 1) (x : Fin m → ℝ) :
    reconstruct (net c w a s e) x (c (.inr (.inr (.inr i)))) = (1-s)/2 := by
  rw [reconstruct, ← w.sum_comp (fun j => (net c w a s e).decoder (c (.inr (.inr (.inr i)))) j *
    hidden (net c w a s e) x j)]
  have hm : 0 ≤ (1-s)/2 := by linarith
  simp [net, dec, bias, relu, max_eq_right hm]

theorem pair_ok (i : Fin r) (he : 0 < e) {x : Fin m → ℝ} (hx : x ∈ Icc 0 1) :
    squaredError (net c w a s e) x (c (.inr (.inl i))) +
      squaredError (net c w a s e) x (c (.inr (.inr (.inl i)))) =
      clippedLoss (1-s) (x (c (.inr (.inl i)))) (x (c (.inr (.inr (.inl i))))) := by
  let X := x (c (.inl a))
  let Y := x (c (.inr (.inl i)))
  let Z := x (c (.inr (.inr (.inl i))))
  let H := anchoredHidden e X Y Z
  have h1 : reconstruct (net c w a s e) x (c (.inr (.inl i))) =
      relu (((1-s) + (H - relu X - e)/e)/2) := by
    rw [reconstruct, ← w.sum_comp (fun j => (net c w a s e).decoder (c (.inr (.inl i))) j *
      hidden (net c w a s e) x j)]
    simp only [Fintype.sum_sum_type, hidden_read, hidden_pair]
    simp [net, dec, bias, ite_mul, X, Y, Z, H]
    congr 1
    field_simp
    ring
  have h2 : reconstruct (net c w a s e) x (c (.inr (.inr (.inl i)))) =
      relu (((1-s) - (H - relu X - e)/e)/2) := by
    rw [reconstruct, ← w.sum_comp (fun j => (net c w a s e).decoder (c (.inr (.inr (.inl i)))) j *
      hidden (net c w a s e) x j)]
    simp only [Fintype.sum_sum_type, hidden_read, hidden_pair]
    simp [net, dec, bias, ite_mul, X, Y, Z, H]
    congr 1
    field_simp
    ring
  rw [squaredError, squaredError, h1, h2]
  exact anchored_pair_loss (1-s) e X Y Z he (hx.1 _) (hx.1 _) (hx.2 _)

theorem net_loss (he : 0 < e) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    populationLoss s (net c w a s e) =
      (r : ℝ) * pairExpectation s (clippedLoss (1-s)) + (t : ℝ) * variance s := by
  let f := risk s (net c w a s e)
  have hread (i : Fin n) : f (c (.inl i)) = 0 :=
    trueRisk hs hs' _ _ (fun _ hx => read_ok c w a i hx)
  have hmiss (i : Fin t) : f (c (.inr (.inr (.inr i)))) = variance s :=
    meanRisk hs hs' _ _ (fun x _ => missing_ok c w a i hs' x)
  have hpair (i : Fin r) : f (c (.inr (.inl i))) + f (c (.inr (.inr (.inl i)))) =
      pairExpectation s (clippedLoss (1-s)) :=
    pairRisk hs hs' _ _ _ (by simp) _ (by unfold Function.uncurry clippedLoss relu; fun_prop)
      (fun _ hx => pair_ok c w a i he hx)
  rw [loss_sum hs hs']
  change ∑ l, f l = _
  rw [← c.sum_comp f, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [hread, Finset.sum_const_zero, zero_add, hmiss]
  rw [← add_assoc, ← Finset.sum_add_distrib]
  simp [hpair]

theorem wide {m k : ℕ} {s δ : ℝ} (hs : 0 < s) (hs' : s < 1)
    (hk : 2 ≤ k) (hm : k < m) (hδ : 0 < δ) :
    frontier m k s δ ≤ ((m-k : ℕ):ℝ) * variance s -
      ((min (k-1) (m-k):ℕ):ℝ) * (1-s) * s^4 / 6 := by
  let R := min (k-1) (m-k)
  let N := k-R
  let T := m-k-R
  have hn : 0 < N := by unfold N R; omega
  let i : Fin N := ⟨0,hn⟩
  have hcol : Fintype.card (Col N R T) = Fintype.card (Fin m) := by
    simp [Col, Fintype.card_sum]
    unfold N T R
    omega
  have hrow : Fintype.card (Row N R) = Fintype.card (Fin k) := by
    simp [Row, Fintype.card_sum]
    unfold N R
    omega
  obtain ⟨col⟩ := Fintype.card_eq.mp hcol
  obtain ⟨row⟩ := Fintype.card_eq.mp hrow
  obtain ⟨d, hd, _, hadm, _, hbound, _⟩ :=
    o48_near_alignment_witness s δ hs hs' hδ k m hk hm
  have hle : frontier m k s δ ≤ populationLoss s (net col row i s d) :=
    csInf_le (frontier_bddBelow m k s δ) ⟨_, net_ok col row i hδ hadm, rfl⟩
  rw [net_loss col row i hd hs.le hs'.le] at hle
  exact hle.trans hbound

theorem theorem3_many {m k : ℕ} {s : ℝ} (hk : 2 ≤ k) (hm : k < m)
    (hs : 0 < s) (hs' : s < 1) :
    Tendsto (frontier m k s) (𝓝[>] 0) (𝓝 (rightLoss m k s)) ∧
    rightLoss m k s ≤ ((m-k : ℕ):ℝ) * variance s -
      ((min (k-1) (m-k):ℕ):ℝ) * (1-s) * s^4 / 6 ∧
    ((m-k : ℕ):ℝ) * variance s - ((min (k-1) (m-k):ℕ):ℝ) * (1-s) * s^4 / 6 <
      frontier m k s 0 := by
  refine ⟨right_limit _ _ _, right_le (fun _ hδ => wide hs hs' hk hm hδ), ?_⟩
  rw [frontier_zero hs.le hs'.le (by omega) hm]
  have hr : (0:ℝ) < ((min (k-1) (m-k):ℕ):ℝ) := by exact_mod_cast (by omega : 0 < min (k-1) (m-k))
  have hq := sub_pos.mpr hs'
  exact sub_lt_self _ (by positivity)

#print axioms theorem3_many

end
end MAIS.AlignmentFrontier.Jump
