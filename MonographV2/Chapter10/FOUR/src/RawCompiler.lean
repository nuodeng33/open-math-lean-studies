import Additional
import SignBudget.CompilerCore
open Set Filter Topology Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
open scoped BigOperators
namespace MF01.General
noncomputable section
set_option autoImplicit false
abbrev RawWeights (m : ℕ) := Fin (width m) → ℝ

def rawPoly (m : ℕ) (z : RawWeights m) : Poly :=
  readout X (weights (slots m z)) m

def rawMap (m : ℕ) (z : RawWeights m) : Coeff (2^m) :=
  fun i => (rawPoly m z).coeff i

theorem rawPoly_feasible (m : ℕ) (z : RawWeights m) : Feasible m (rawPoly m z) :=
  readout_feasible _ _

lemma weights_slots_encode (m : ℕ) (c : ℕ → ℕ → ℝ) :
    weights (slots m (encode m c)) = slots m (encode m (weights c)) := by
  funext j i
  simp only [weights,row,slots]
  split <;> simp [encode,weights,row]

theorem rawPoly_complete {m : ℕ} {p : Poly} (hp : Feasible m p) :
    ∃ z, rawPoly m z = p := by
  obtain ⟨c,hc⟩ := readout_complete hp
  refine ⟨encode m c,?_⟩
  unfold rawPoly
  rw [weights_slots_encode,readout_encode,hc]

lemma coeff_polyVec {n : ℕ} (x : Coeff n) (i : Fin (n+1)) :
    (polyVec x).coeff i = x i := by
  classical
  simp only [polyVec,finsetSum_coeff,coeff_C_mul,coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have hn : j.val ≠ i.val := fun h => hj (Fin.ext h)
    simp [Ne.symm hn]
  · simp

lemma polyVec_coeff {n : ℕ} {p : Poly} (hp : p.natDegree ≤ n) :
    polyVec (fun i : Fin (n+1) => p.coeff i) = p := by
  rw [polyVec,Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j) * X ^ j)]
  exact (p.as_sum_range_C_mul_X_pow' (by omega)).symm

theorem rawMap_polyVec (m : ℕ) (z : RawWeights m) : polyVec (rawMap m z) = rawPoly m z :=
  polyVec_coeff (rawPoly_feasible m z).bound

theorem rawMap_range (m : ℕ) (p : Poly) :
    Feasible m p ↔ ∃ z : RawWeights m, polyVec (rawMap m z) = p := by
  constructor
  · intro hp
    obtain ⟨z,hz⟩ := rawPoly_complete hp
    exact ⟨z,(rawMap_polyVec m z).trans hz⟩
  · rintro ⟨z,hz⟩
    rw [rawMap_polyVec] at hz
    rw [←hz]
    exact rawPoly_feasible m z

theorem continuous_rawMap (m : ℕ) : Continuous (rawMap m) := by
  classical
  have hslots (j i : ℕ) : Continuous (fun z : RawWeights m => slots m z j i) := by
    unfold slots
    split
    · exact continuous_apply _
    · exact continuous_const
  have hline (l j k : ℕ)
      (hc : ∀ i k : ℕ, Continuous (fun z : RawWeights m => (wire X (weights (slots m z)) l i : Poly).coeff k)) :
      Continuous (fun z : RawWeights m => (line l (wire X (weights (slots m z)) l)
        (weights (slots m z) j) : Poly).coeff k) := by
    simp only [line,finsetSum_coeff,weights,row,coeff_C_mul]
    exact continuous_finsetSum _ (fun i _ => (hslots j i).mul (hc i k))
  have hwire (l : ℕ) : ∀ i k : ℕ, Continuous (fun z : RawWeights m => (wire X (weights (slots m z)) l i : Poly).coeff k) := by
    induction l with
    | zero =>
      intro i k
      simp only [wire]
      split <;> exact continuous_const
    | succ l ih =>
      intro i k
      simp only [wire]
      split
      · simp only [coeff_mul]
        apply continuous_finsetSum
        intro a _
        exact (hline l (2*l) a.1 ih).mul (hline l (2*l+1) a.2 ih)
      · exact ih i k
  apply continuous_pi
  intro i
  exact hline m (2*m) i (hwire m)

/-- Input sign flip on each original coefficient row; slot i=1 is X. -/
def flipInput (c : ℕ → ℕ → ℝ) (j i : ℕ) : ℝ :=
  if i = 1 then -c j i else c j i

lemma line_flipInput (j : ℕ) (w v : ℕ → ℝ) (c : ℕ → ℝ)
    (hw : ∀ i < j+2, w i = if i=1 then -v i else v i) :
    line j w (fun i => if i=1 then -c i else c i) = line j v c := by
  unfold line
  apply Finset.sum_congr rfl
  intro i hi
  rw [hw i (Finset.mem_range.mp hi)]
  by_cases h : i=1 <;> simp [h]

lemma wire_flipInput (x : ℝ) (c : ℕ → ℕ → ℝ) (j i : ℕ) (hi : i<j+2) :
    wire x (flipInput c) j i = if i=1 then -wire (-x) c j i else wire (-x) c j i := by
  induction j generalizing i with
  | zero =>
    have h : i=0 ∨ i=1 := by omega
    rcases h with rfl|rfl <;> simp [wire]
  | succ j ih =>
    simp only [wire]
    split
    · rename_i h
      have hne : i≠1 := by omega
      simp only [hne,ite_false]
      have h1 := line_flipInput j (wire x (flipInput c) j) (wire (-x) c j) (c (2*j)) ih
      have h2 := line_flipInput j (wire x (flipInput c) j) (wire (-x) c j) (c (2*j+1)) ih
      change line j (wire x (flipInput c) j) (flipInput c (2*j)) = _ at h1
      change line j (wire x (flipInput c) j) (flipInput c (2*j+1)) = _ at h2
      rw [h1,h2]
    · exact ih i (by omega)

lemma readout_flipInput (x : ℝ) (c : ℕ → ℕ → ℝ) (m : ℕ) :
    readout x (flipInput c) m = readout (-x) c m :=
  line_flipInput _ _ _ _ (wire_flipInput x c m)

def flipReadout (c : ℕ → ℕ → ℝ) (m : ℕ) : ℕ → ℕ → ℝ :=
  extend (flipInput c) m (fun i => -flipInput c (2*m) i) (fun _ => 0)

lemma readout_flipReadout (x : ℝ) (c : ℕ → ℕ → ℝ) (m : ℕ) :
    readout x (flipReadout c m) m = -readout (-x) c m := by
  have hw : wire x (flipReadout c m) m = wire x (flipInput c) m :=
    wire_congr x (fun j i hj _ => by simp [flipReadout,extend,hj])
  rw [← readout_flipInput x c m]
  unfold readout
  rw [hw,show flipReadout c m (2*m) = (fun i => -flipInput c (2*m) i) by simp [flipReadout,extend]]
  unfold line
  simp only [neg_mul,Finset.sum_neg_distrib]

lemma eval_rawPoly (m : ℕ) (z : RawWeights m) (x : ℝ) :
    (rawPoly m z).eval x = readout x (slots m z) m := by
  change evalRingHom x (readout X (weights (slots m z)) m) = _
  rw [readout_map,show evalRingHom x X = x from eval_X]
  have hw : (fun j i => evalRingHom x (weights (slots m z) j i)) = slots m z := by
    funext j i
    exact eval_C
  rw [hw]

theorem raw_signReflect_range (m : ℕ) (z : RawWeights m) :
    ∃ z' : RawWeights m, rawMap m z' = signReflect (rawMap m z) := by
  refine ⟨encode m (flipReadout (slots m z) m),?_⟩
  have hp : polyVec (rawMap m (encode m (flipReadout (slots m z) m))) =
      polyVec (signReflect (rawMap m z)) := by
    apply Polynomial.funext
    intro x
    rw [rawMap_polyVec,eval_rawPoly,readout_encode,readout_flipReadout,eval_polyVec,eval_signReflect,
      ← eval_polyVec,rawMap_polyVec,eval_rawPoly]
  funext i
  have hc := congrArg (fun p : Poly => p.coeff i) hp
  simpa only [coeff_polyVec] using hc

def signPositive {m : ℕ} (b : Bool) (p : Coeff (2^m)) : Prop :=
  if b then p (Fin.last (2^m)) > 0 else p (Fin.last (2^m)) < 0

def rawSignImage (m : ℕ) (b : Bool) : Set (Coeff (2^m)) :=
  {p | p ∈ range (rawMap m) ∧ signPositive b p}

def rawSignClosed (m : ℕ) (b : Bool) := closure (rawSignImage m b)

lemma signReflect_even_top {m : ℕ} (hm : 1 ≤ m) (p : Coeff (2^m)) :
    signReflect p (Fin.last (2^m)) = -p (Fin.last (2^m)) := by
  have he : Even (2^m) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_succ]
    exact Nat.even_mul.mpr (Or.inr (by decide))
  simp [signReflect,he.neg_pow]

lemma continuous_signReflect {n : ℕ} : Continuous (signReflect (n:=n)) := by
  apply continuous_pi
  intro i
  exact ((continuous_apply i).mul continuous_const).neg

theorem rawSignClosed_reflect {m : ℕ} (hm : 1 ≤ m) (b : Bool) (p : Coeff (2^m))
    (hp : p ∈ rawSignClosed m b) : signReflect p ∈ rawSignClosed m (!b) := by
  apply closure_mono _ (image_closure_subset_closure_image continuous_signReflect (mem_image_of_mem _ hp))
  rintro q ⟨u,⟨⟨z,rfl⟩,hu⟩,rfl⟩
  refine ⟨raw_signReflect_range m z,?_⟩
  cases b <;> simp [signPositive,signReflect_even_top hm] at hu ⊢ <;> linarith

end
end MF01.General
