module

public import SignBudget.Moments
public import SignBudget.Critical

@[expose] public section

/-!
# An explicit universal straight-line program

Rows `2*j` and `2*j+1` specify the operands of gate `j`, starting
at zero. Row `2*m` specifies the final linear readout. Each row is
padded to length `m+2`. The same formulas are interpreted in the
polynomial ring in the input and in the polynomial ring in the weights.
-/

set_option autoImplicit false
open Polynomial Finset
noncomputable section
namespace SignBudget.Pencil

def width (m : ℕ) : ℕ := (2*m+1)*(m+2)

namespace Compiler

variable {R T : Type} [CommRing R] [CommRing T]

def line (j : ℕ) (w a : ℕ → R) : R :=
  ∑ i ∈ range (j+2), a i * w i

def wire (x : R) (c : ℕ → ℕ → R) : ℕ → ℕ → R
  | 0 => fun i => if i = 0 then 1 else x
  | j+1 => fun i => if i = j+2 then
      line j (wire x c j) (c (2*j)) * line j (wire x c j) (c (2*j+1))
    else wire x c j i

def readout (x : R) (c : ℕ → ℕ → R) (m : ℕ) : R :=
  line m (wire x c m) (c (2*m))

def slots (m : ℕ) (z : Fin (width m) → R) (j i : ℕ) : R :=
  if h : (m+2)*j+i < width m then z ⟨_,h⟩ else 0

def encode (m : ℕ) (c : ℕ → ℕ → R) (i : Fin (width m)) : R :=
  c (i.val / (m+2)) (i.val % (m+2))

theorem slots_encode (m : ℕ) (c : ℕ → ℕ → R) {j i : ℕ}
    (hj : j < 2*m+1) (hi : i < m+2) :
    slots m (encode m c) j i = c j i := by
  have hb : (m+2)*j+i < width m := by
    unfold width
    rw [Nat.mul_comm (2*m+1)]
    exact (Nat.add_lt_add_left hi _).trans_le
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj)
  simp only [slots,dite_eq_left hb, encode,Nat.mul_add_div (show m+2 > 0 by omega),
    Nat.div_eq_of_lt hi,add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hi]

theorem line_map (f : R →+* T) (j : ℕ) (w a : ℕ → R) :
    f (line j w a) = line j (fun i => f (w i)) (fun i => f (a i)) := by
  simp [line]

theorem wire_map (f : R →+* T) (x : R) (c : ℕ → ℕ → R) (j : ℕ) :
    (fun i => f (wire x c j i)) = wire (f x) (fun k i => f (c k i)) j := by
  induction j with
  | zero => funext i; simp only [wire]; split <;> simp
  | succ j ih =>
    funext i
    simp only [wire]
    split
    · rw [map_mul, line_map, line_map, ih]
    · exact congrFun ih i

theorem readout_map (f : R →+* T) (x : R) (c : ℕ → ℕ → R) (m : ℕ) :
    f (readout x c m) = readout (f x) (fun j i => f (c j i)) m := by
  rw [readout,line_map,wire_map,readout]

theorem line_congr {j : ℕ} {w a b : ℕ → R}
    (h : ∀ i, i < j+2 → a i = b i) : line j w a = line j w b := by
  apply sum_congr rfl
  intro i hi
  rw [h i (mem_range.mp hi)]

theorem wire_congr (x : R) {j : ℕ} {c c' : ℕ → ℕ → R}
    (h : ∀ k i, k < 2*j → i < j+2 → c k i = c' k i) :
    wire x c j = wire x c' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have he := ih fun k i hk hi => h k i (by omega) (by omega)
    funext i
    simp only [wire,he]
    split
    · congr 1
      · exact line_congr fun i hi => h _ i (by omega) (by omega)
      · exact line_congr fun i hi => h _ i (by omega) (by omega)
    · rfl

theorem readout_encode (m : ℕ) (c : ℕ → ℕ → R) (x : R) :
    readout x (slots m (encode m c)) m = readout x c m := by
  have he : wire x (slots m (encode m c)) m = wire x c m :=
    wire_congr x (fun _ _ hj hi => slots_encode m c (by omega) hi)
  simp only [readout,he]
  exact line_congr fun i hi => slots_encode m c (by omega) hi

def row (a : ℕ → ℝ) (i : ℕ) : Poly := C (a i)

def weights (c : ℕ → ℕ → ℝ) (j : ℕ) := row (c j)

theorem line_mem {j : ℕ} {S : Pool} {w : ℕ → Poly}
    (hw : ∀ i, i < j+2 → w i ∈ S) (a : ℕ → ℝ) :
    line j w (row a) ∈ S :=
  S.sum_mem fun i hi => scale (a i) (hw i (mem_range.mp hi))

theorem wires_built (c : ℕ → ℕ → ℝ) (m : ℕ) :
    ∃ S, Built m S ∧ ∀ i, i < m+2 → wire X (weights c) m i ∈ S := by
  induction m with
  | zero =>
    refine ⟨_, Built.start, ?_⟩
    intro i _
    simp only [wire]
    split
    · simpa using Built.start.const_mem 1
    · exact Built.start.x_mem
  | succ m ih =>
    obtain ⟨S,hS,h⟩ := ih
    have h₁ := line_mem h (c (2*m))
    have h₂ := line_mem h (c (2*m+1))
    refine ⟨_,hS.gate h₁ h₂,?_⟩
    intro i hi
    simp only [wire]
    split
    · exact made _ _ _
    · exact old (h i (by omega)) _ _

theorem readout_feasible (c : ℕ → ℕ → ℝ) (m : ℕ) :
    Feasible m (readout X (weights c) m) := by
  obtain ⟨S,hS,h⟩ := wires_built c m
  exact ⟨_,hS,line_mem h (c (2*m))⟩

/-- Replace the two rows for gate `m`, keeping every earlier gate fixed. -/
def extend (c : ℕ → ℕ → ℝ) (m : ℕ) (a b : ℕ → ℝ) (j : ℕ) : ℕ → ℝ :=
  if j < 2*m then c j else if j = 2*m then a else b

theorem wires_span {m : ℕ} {S : Pool} (hs : Built m S) :
    ∃ c : ℕ → ℕ → ℝ, ∀ P ∈ S, ∃ a : ℕ → ℝ,
      line m (wire X (weights c) m) (row a) = P := by
  induction hs with
  | start =>
    refine ⟨fun _ _ => 0, ?_⟩
    intro P hP
    refine ⟨P.coeff,?_⟩
    have h := eq_X_add_C_of_degree_le_one (mem_degreeLE.mp hP)
    simpa [line,row,wire,sum_range_succ,add_comm] using h.symm
  | @gate m S f g hS hf hg ih =>
    obtain ⟨c,h⟩ := ih
    obtain ⟨a,ha⟩ := h f hf
    obtain ⟨b,hb⟩ := h g hg
    let c' := extend c m a b
    let w : ℕ → Poly := wire X (weights c) m
    have he : wire X (weights c') m = w :=
      wire_congr X (by
        intro k i hk _
        simp [weights,row,c',extend,hk])
    have hgates : wire X (weights c') (m+1) =
        fun i => if i = m+2 then f*g else w i := by
      funext i
      have he₁ : weights c' (2*m) = row a := by simp [weights,c',extend]
      have he₂ : weights c' (2*m+1) = row b := by simp [weights,c',extend]
      simp only [wire,he,he₁,he₂]
      change (if _ then line m (wire X (weights c) m) _ *
        line m (wire X (weights c) m) _ else _) = _
      rw [ha,hb]
    refine ⟨c', ?_⟩
    intro P hP
    obtain ⟨u,r,hr,rfl⟩ := mem_step.mp hP
    obtain ⟨d,hd⟩ := h r hr
    let e : ℕ → ℝ := fun i => if i = m+2 then u else d i
    refine ⟨e,?_⟩
    rw [hgates,line,show m+1+2 = m+2+1 by omega,sum_range_succ]
    rw [add_comm (C u * (f*g))]
    congr 1
    · rw [← hd]
      apply sum_congr rfl
      intro i hi
      have hne : i ≠ m+2 := ne_of_lt (mem_range.mp hi)
      simp [row,e,hne,w]
    · simp [row,e]

theorem readout_complete {m : ℕ} {P : Poly} (hp : Feasible m P) :
    ∃ c : ℕ → ℕ → ℝ, readout X (weights c) m = P := by
  obtain ⟨S,hS,hP⟩ := hp
  obtain ⟨c,hc⟩ := wires_span hS
  obtain ⟨a,ha⟩ := hc P hP
  let c' := extend c m a a
  have he : wire X (weights c') m = wire X (weights c) m :=
    wire_congr X (by
      intro k i hk _
      simp [weights,row,c',extend,hk])
  refine ⟨c',?_⟩
  rw [readout,he,show weights c' (2*m) = row a by simp [weights,c',extend],ha]

def atSample (m : ℕ) (x : ℝ) : Form (width m) :=
  readout (MvPolynomial.C x) (slots m MvPolynomial.X) m

theorem eval_atSample (m : ℕ) (z : Fin (width m) → ℝ) (x : ℝ) :
    MvPolynomial.eval z (atSample m x) =
      (readout X (weights (slots m z)) m).eval x := by
  have he : (fun j i => MvPolynomial.eval z (slots m MvPolynomial.X j i)) =
      slots m z := by
    funext j i
    simp only [slots]
    split <;> simp
  rw [atSample,readout_map,he,MvPolynomial.eval_C]
  change _ = evalRingHom x (readout X (weights (slots m z)) m)
  rw [readout_map]
  have hw : (fun j i => evalRingHom x (weights (slots m z) j i)) =
      slots m z := by
    funext j i
    exact eval_C
  rw [hw,show (evalRingHom x) X = x from eval_X]

end Compiler

open Compiler

/-- A multivariate polynomial in the straight-line program coefficients.
The inputs at the finitely many positive and negative nodes are scalars. -/
def score (m p : ℕ) (δ : ℝ) : Form (width m) :=
  ∑ i, ((atSample m (nodes (2^m) p δ i)-1)^(2*p) +
    (atSample m (-nodes (2^m) p δ i)+1)^(2*p))

theorem score_eval (m p : ℕ) (δ : ℝ) (z : Fin (width m) → ℝ) :
    MvPolynomial.eval z (score m p δ) =
      moment (2^m) p δ (readout X (weights (slots m z)) m) := by
  simp only [score,moment,map_sum,map_add,map_sub,map_pow,map_one,eval_atSample]

theorem score_sound (m p : ℕ) (δ : ℝ) (z : Fin (width m) → ℝ) :
    ∃ P, Feasible m P ∧ MvPolynomial.eval z (score m p δ) = moment (2^m) p δ P :=
  ⟨_, readout_feasible _ _, score_eval m p δ z⟩

theorem score_complete (p : ℕ) (δ : ℝ) {m : ℕ} {P : Poly} (hp : Feasible m P) :
    ∃ z, MvPolynomial.eval z (score m p δ) = moment (2^m) p δ P := by
  obtain ⟨c,hc⟩ := readout_complete hp
  refine ⟨encode m c,?_⟩
  have he : readout X (weights (slots m (encode m c))) m =
      readout X (weights c) m := by
    have he' := readout_encode m (weights c) X
    have hs : weights (slots m (encode m c)) = slots m (encode m (weights c)) := by
      funext j i
      simp only [weights,row,slots]
      split <;> simp [encode,weights,row]
    rw [hs,he']
  rw [score_eval, he,hc]

namespace Compiler

open MvPolynomial

theorem line_degree {j m : ℕ} {w a : ℕ → Form m}
    (h : ∀ i, (w i).totalDegree+2 ≤ 2^(j+1))
    (ha : ∀ i, (a i).totalDegree ≤ 1) :
    (line j w a).totalDegree ≤ 2^(j+1)-1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by have := ha i; have := h i; omega)

theorem slots_degree (m j i : ℕ) :
    (slots m MvPolynomial.X j i : Form (width m)).totalDegree ≤ 1 := by
  unfold slots
  split <;> simp

theorem wire_degree (m j : ℕ) (x : ℝ) (i : ℕ) :
    (wire (MvPolynomial.C x) (slots m MvPolynomial.X) j i).totalDegree+2
      ≤ 2^(j+1) := by
  induction j generalizing i with
  | zero => simp only [wire]; split <;> simp
  | succ j ih =>
    simp only [wire]
    split
    · have h₁ := line_degree (j := j) ih (slots_degree m (2*j))
      have h₂ := line_degree (j := j) ih (slots_degree m (2*j+1))
      rw [pow_succ 2 (j+1)]
      have hpow : 0 < (2:ℕ)^(j+1) := by positivity
      refine le_trans (Nat.add_le_add_right (totalDegree_mul _ _) 2) ?_
      omega
    · rw [pow_succ 2 (j+1)]
      exact (ih i).trans (by omega)

theorem sample_degree (m : ℕ) (x : ℝ) :
    (atSample m x).totalDegree ≤ 2^(m+1)-1 :=
  line_degree (wire_degree m m x) (slots_degree m (2*m))

end Compiler

theorem score_degree (m p : ℕ) (δ : ℝ) :
    (score m p δ).totalDegree ≤ 2*p*(2^(m+1)-1) := by
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · apply (MvPolynomial.totalDegree_pow _ _).trans
    apply Nat.mul_le_mul_left
    apply (MvPolynomial.totalDegree_sub _ _).trans
    exact max_le (sample_degree m _) (by simp)
  · apply (MvPolynomial.totalDegree_pow _ _).trans
    apply Nat.mul_le_mul_left
    apply (MvPolynomial.totalDegree_add _ _).trans
    exact max_le (sample_degree m _) (by simp)

end SignBudget.Pencil
