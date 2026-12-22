module

public import StructureCompetition.CubicArithmetic.MassOracle

@[expose] public section

namespace StructureCompetition.CubicArithmetic

open StructureCompetition.CubicMenus
open scoped Matrix.Norms.L2Operator

variable {n j : ℕ} {b w : ℚ} {a : ℝ} {𝕜 : Type*} [RCLike 𝕜]

inductive Exponent
  | one | two
  deriving DecidableEq, Repr

def degree : Exponent → ℕ
  | .one => 1
  | .two => 2

lemma degree_pos (e : Exponent) : 1 ≤ (degree e : ℝ) := by
  cases e <;> norm_num [degree]

def oracle (e : Exponent) (b w : ℚ) : MassOracle :=
  match e with
  | .one => exactOracle (massOne b w)
  | .two => exactOracle (massTwo b w)

theorem oracle_correct (e : Exponent) (b w : ℚ) :
    OracleCorrect (oracle e b w) b (degree e) w := by
  cases e with
  | one => simpa [oracle,degree] using oracleOne_correct b w
  | two => simpa [oracle,degree] using oracleTwo_correct b w

def rationalCap (n : ℕ) (e : Exponent) (b : ℚ) : ℕ :=
  min n (⌈(b ^ degree e)⁻¹⌉₊ - 1)

lemma ceil_cast_rat (x : ℚ) : ⌈x⌉₊ = ⌈(x:ℝ)⌉₊ := by
  apply le_antisymm
  · rw [Nat.ceil_le]
    exact_mod_cast (Nat.le_ceil (x:ℝ))
  · rw [Nat.ceil_le]
    exact_mod_cast (Nat.le_ceil x)

theorem rationalCap_correct (n : ℕ) (e : Exponent) (hb : 0 < b) :
    rationalCap n e b = outlierCap n b (degree e) := by
  rw [rationalCap,ceil_cast_rat,Rat.cast_inv,Rat.cast_pow,outlierCap,
    Real.rpow_neg (by positivity),Real.rpow_natCast]

def exactCuts (n N : ℕ) : List ℕ :=
  (List.range (cutCount n N)).map (fun i => i*(n-N+1)+(n-N))

lemma exactCuts_finset {N : ℕ} (hN : N ≤ n) :
    (exactCuts n N).toFinset = (endpointCuts n N hN).image Fin.val := by
  rw [exactCuts,List.toFinset_map,List.toFinset_range,endpointCuts,Finset.image_image]
  ext x
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨⟨i,Finset.mem_range.mp hi⟩,Finset.mem_univ _,rfl⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,rfl⟩

lemma exactCuts_sorted (n N : ℕ) : (exactCuts n N).Pairwise (· < ·) := by
  rw [exactCuts,List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h =>
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right h (by omega)) _

lemma positiveCuts_sorted (n : ℕ) (b t w : ℝ) :
    (cutList n b t w (stopIndex n b t w)).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [cutList,List.length_map,List.length_range] at hi hj
  have h : i < stopIndex n b t w := by omega
  have hnot := (stopIndex_le_iff n b t w i).not.mp h.not_ge
  have hlt : (greedyCut n b t w i).val < n := by omega
  have hjump : greedyCut n b t w i < greedyCut n b t w (i+1) := by
    rw [greedyCut]
    exact jump_progress b t w hlt
  simp only [cutList,List.getElem_map,List.getElem_range]
  exact Fin.mk_lt_mk.mp (hjump.trans_le (greedy_mono n b t w hij))

/-- Tail-recursive executable with early termination. -/
def walk (O : MassOracle) (n : ℕ) : ℕ → Scan → Scan
  | 0, r => r
  | k+1, r =>
    if n-r.start ≤ r.here then r
    else
      let q := jumpBy O n r.here
      walk O n k ⟨r.start,q.1,q.1::r.rev,r.calls+q.2⟩

lemma walk_eq (O : MassOracle) (n k i : ℕ) :
    walk O n k (runBy O n i) = runBy O n (i+k) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have h := ih (i+1)
    rw [show i+1+k = i+(k+1) by omega] at h
    rw [← h,walk]
    conv_rhs => arg 4; rw [runBy]
    dsimp only
    split
    next h =>
      suffices hh : ∀ k, walk O n k (runBy O n i) = runBy O n i from (hh k).symm
      intro l
      cases l with
      | zero => rfl
      | succ l => rw [walk,ite_eq_left h]
    next => rfl

def positiveMenu (O : MassOracle) (n j : ℕ) : Option (List ℕ) :=
  if j = 0 then none
  else
    let r := walk O n (j-1) (runBy O n 0)
    if n-r.start ≤ r.here then some r.rev.reverse else none

theorem positiveMenu_eq (O : MassOracle) (n j : ℕ) : positiveMenu O n j = solveBy O n j := by
  simp only [positiveMenu,walk_eq,Nat.zero_add,solveBy]

/-- All arithmetic is exact. A zero threshold uses the independent
closed form and does not invoke any radical comparisons. -/
def solve (n : ℕ) (e : Exponent) (b w : ℚ) (j : ℕ) : Option (List ℕ) :=
  if w = 0 then
    let N := rationalCap n e b
    if cutCount n N ≤ j then some (exactCuts n N) else none
  else positiveMenu (oracle e b w) n j

end StructureCompetition.CubicArithmetic
