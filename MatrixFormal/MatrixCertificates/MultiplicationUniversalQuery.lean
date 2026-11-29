import MatrixCertificates.MultiplicationHole

/-! Semantics of the unrestricted degree-32 real query in
`MultiplicationBudget/degree32/global_query.py`. Every gate has two independent
rows of real weights. Within a row the scalar multiplies 1, and the remaining
weights multiply X and the earlier products in chronological order. -/
namespace MultiplicationBudget.UniversalQuery
open Polynomial Normal
noncomputable section

abbrev Row (k : ℕ) := ℝ × (Fin k → ℝ)

/-- After k nonconstant registers are available, exactly n products remain. -/
def Weights (k : ℕ) : ℕ → Type
  | 0 => Row k
  | n+1 => Row k × Row k × Weights (k+1) n

/-- The span library keeps the newest register first. -/
def row {k : ℕ} (w : Row k) (bs : List ℝ[X]) : ℝ[X] :=
  C w.1 + linearPart bs (List.ofFn w.2).reverse

private theorem row_mem {k : ℕ} (w : Row k) (bs : List ℝ[X]) : row w bs ∈ spanList bs :=
  (spanList bs).add_mem (c_mem _ _) (linearPart_mem _ _)

private theorem exists_row {bs : List ℝ[X]} {p : ℝ[X]} (hp : p ∈ spanList bs) :
    ∃ w : Row bs.length, row w bs = p := by
  obtain ⟨a, cs, length_eq, e⟩ := repr_linear hp
  have hw : ∃ f : Fin bs.length → ℝ, List.ofFn f = cs.reverse := by
    have len : cs.reverse.length = bs.length := by simp [length_eq]
    rw [← len]
    exact ⟨cs.reverse.get, List.ofFn_get _⟩
  obtain ⟨f,hf⟩ := hw
  exact ⟨(a,f), by simpa [row, hf] using e.symm⟩

def run {k : ℕ} (bs : List ℝ[X]) : (n : ℕ) → Weights k n → ℝ[X]
  | 0, w => row w bs
  | n+1, w => run (k := k+1) (row w.1 bs * row w.2.1 bs :: bs) n w.2.2

theorem computes_iff_run (bs : List ℝ[X]) (n : ℕ) (p : ℝ[X]) :
    Computes (spanList bs) n p ↔ ∃ w : Weights bs.length n, run bs n w = p := by
  induction n generalizing bs with
  | zero =>
    constructor
    · intro h; cases h with | finish hp => exact exists_row hp
    · rintro ⟨w,rfl⟩; exact .finish (row_mem w bs)
  | succ n ih =>
    constructor
    · intro h
      cases h with
      | gate hf hg rest =>
        obtain ⟨a,rfl⟩ := exists_row hf
        obtain ⟨b,rfl⟩ := exists_row hg
        obtain ⟨u,hu⟩ := (ih (_ :: bs)).mp rest
        exact ⟨(a,b,u),hu⟩
    · rintro ⟨⟨a,b,u⟩,h⟩
      exact .gate (row_mem a bs) (row_mem b bs) ((ih (_ :: bs)).mpr ⟨u,h⟩)

private theorem inputs_eq : inputs ℝ = spanList ([Polynomial.X] : List ℝ[X]) := by
  apply le_antisymm inputs_le
  apply sup_le <;> apply Submodule.span_le.mpr <;> rintro _ ⟨⟩ <;>
    exact Submodule.subset_span (by simp)

private theorem pad {V : Space ℝ} {p : ℝ[X]} {m n : ℕ}
    (prog : Computes V m p) (h : m ≤ n) : Computes V n p := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simpa using prog
  | succ d ih =>
    exact .gate (f:=(0:ℝ[X])) (g:=0) (Submodule.zero_mem _) (Submodule.zero_mem _)
      (by simpa using ih)

abbrev SixWeights := Weights 1 6

def output (w : SixWeights) : ℝ[X] := run [Polynomial.X] 6 w

theorem computes_iff_output (p : ℝ[X]) :
    (∃ n ≤ 6, Computes (inputs ℝ) n p) ↔ ∃ w : SixWeights, output w = p := by
  rw [inputs_eq]
  constructor
  · rintro ⟨n,hn,h⟩
    exact (computes_iff_run [Polynomial.X] 6 p).mp (pad h hn)
  · intro h
    exact ⟨6,le_rfl,(computes_iff_run [Polynomial.X] 6 p).mpr h⟩

theorem output_bound (w : SixWeights) : (output w).natDegree ≤ 64 := by
  have h := (computes_iff_run [Polynomial.X] 6 _).mpr ⟨w,rfl⟩
  exact remaining_bound h 1 (fun v hv => by simpa using compatible_start.span_degree_le hv)

/-- Arithmetic interpretation of a row on zero-extended coefficient arrays. -/
def linearCoeffs : List (ℕ → ℝ) → List ℝ → ℕ → ℝ
  | b::bs, c::cs, j => c * b j + linearCoeffs bs cs j
  | _, _, _ => 0

def rowCoeffs {k : ℕ} (w : Row k) (bs : List (ℕ → ℝ)) (j : ℕ) : ℝ :=
  (if j = 0 then w.1 else 0) + linearCoeffs bs (List.ofFn w.2).reverse j

def convolution (f g : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j+1), f i * g (j-i)

private theorem linear_coeff (bs : List ℝ[X]) (cs : List ℝ) (j : ℕ) :
    (linearPart bs cs).coeff j = linearCoeffs (bs.map Polynomial.coeff) cs j := by
  induction bs generalizing cs with
  | nil => cases cs <;> simp [linearPart,linearCoeffs]
  | cons b bs ih => cases cs <;> simp [linearPart,linearCoeffs,ih,smul_eq_mul]

private theorem row_coeff {k : ℕ} (w : Row k) (bs : List ℝ[X]) :
    (row w bs).coeff = rowCoeffs w (bs.map Polynomial.coeff) := by
  funext j
  simp [row,rowCoeffs,coeff_C,linear_coeff]

private theorem prod_coeff (f g : ℝ[X]) : (f*g).coeff = convolution f.coeff g.coeff := by
  funext j
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

def runCoeffs {k : ℕ} (bs : List (ℕ → ℝ)) : (n : ℕ) → Weights k n → ℕ → ℝ
  | 0, w => rowCoeffs w bs
  | n+1, w => runCoeffs (k := k+1)
      (convolution (rowCoeffs w.1 bs) (rowCoeffs w.2.1 bs) :: bs) n w.2.2

theorem run_coeff {k : ℕ} (bs : List ℝ[X]) (n : ℕ) (w : Weights k n) :
    (run bs n w).coeff = runCoeffs (bs.map Polynomial.coeff) n w := by
  induction n generalizing k bs with
  | zero => exact row_coeff w bs
  | succ n ih =>
    simp only [run,runCoeffs,ih,List.map_cons,prod_coeff,row_coeff]

def sample (w : SixWeights) : ℕ → ℝ := runCoeffs [fun j => if j=1 then 1 else 0] 6 w

theorem sample_eq_coeff (w : SixWeights) : sample w = (output w).coeff := by
  have hx : (Polynomial.X : ℝ[X]).coeff = fun j => if j = 1 then 1 else 0 := by
    funext j; by_cases h : j = 1 <;> simp [coeff_X, h, Ne.symm]
  unfold sample output
  rw [run_coeff, List.map_cons, List.map_nil, hx]

/-- Exactly the constraints on the 65 output slots of the six-gate emitter. -/
def exact32 (w : SixWeights) : Prop :=
  sample w 32 ≠ 0 ∧ ∀ j : Fin 65, 32 < j.val → sample w j = 0

theorem exact32_iff (w : SixWeights) : exact32 w ↔ (output w).natDegree = 32 := by
  rw [exact32,sample_eq_coeff]
  constructor
  · rintro ⟨lead,high⟩
    apply Nat.le_antisymm _ (le_natDegree_of_ne_zero lead)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    by_cases h : j < 65
    · exact high ⟨j,h⟩ hj
    · exact coeff_eq_zero_of_natDegree_lt (by have := output_bound w; omega)
  · intro h
    refine ⟨?_,fun j hj => coeff_eq_zero_of_natDegree_lt (by omega)⟩
    rw [← h,coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    intro z
    simp [z] at h

theorem coefficient_outputs_iff (v : Fin 33 → ℝ) :
    v ∈ Upper.coefficientOutputs 32 ↔ ∃ w : SixWeights, exact32 w ∧ ∀ i, v i = sample w i := by
  constructor
  · rintro ⟨p,n,hn,hp,degree,hv⟩
    obtain ⟨w,rfl⟩ := (computes_iff_output p).mp ⟨n,hn,hp⟩
    exact ⟨w,(exact32_iff w).mpr degree,by simpa only [sample_eq_coeff] using hv⟩
  · rintro ⟨w,degree,hv⟩
    obtain ⟨n,hn,hp⟩ := (computes_iff_output _).mpr ⟨w,rfl⟩
    exact ⟨output w,n,hn,hp,(exact32_iff w).mp degree,by simpa only [sample_eq_coeff] using hv⟩

/-- The free-center query: there is a positive-radius open coefficient box,
centered at an exactly-degree-32 target, containing no exact-degree output. -/
def holeSentence : Prop :=
  ∃ (y : Fin 33 → ℝ) (r : ℝ), y (Fin.last 32) ≠ 0 ∧ 0 < r ∧
    ¬ ∃ w : SixWeights, exact32 w ∧
      ∀ i, y i - sample w i < r ∧ sample w i - y i < r

theorem holeSentence_iff_not_dense : holeSentence ↔ ¬ SixDenseAt 32 := by
  classical
  constructor
  · rintro ⟨y,r,lead,hr,miss⟩ dense
    obtain ⟨v,hv,hd⟩ := Metric.mem_closure_iff.mp (dense y lead) r hr
    obtain ⟨w,degree,eq⟩ := (coefficient_outputs_iff v).mp hv
    apply miss
    refine ⟨w,degree,fun i => ?_⟩
    have h := (dist_pi_lt_iff hr).mp hd i
    rw [Real.dist_eq,eq i,abs_lt] at h
    exact ⟨h.2,by linarith [h.1]⟩
  · intro h
    unfold SixDenseAt at h
    push_neg at h
    obtain ⟨y,lead,out⟩ := h
    rw [Metric.mem_closure_iff] at out
    push_neg at out
    obtain ⟨r,hr,sep⟩ := out
    refine ⟨y,r,lead,hr,?_⟩
    rintro ⟨w,degree,close⟩
    let v : Fin 33 → ℝ := fun i => sample w i
    have hv := (coefficient_outputs_iff v).mpr ⟨w,degree,fun _ => rfl⟩
    apply (not_lt_of_ge (sep v hv))
    apply (dist_pi_lt_iff hr).mpr
    intro i
    rw [Real.dist_eq,abs_lt]
    exact ⟨by dsimp [v]; linarith [(close i).2], (close i).1⟩

theorem holeSentence_iff_dSix_eq_thirty : holeSentence ↔ dSix = 30 := by
  rw [holeSentence_iff_not_dense, ← dSix_eq_thirty_two_iff]
  rcases dSix_eq_thirty_or_thirty_two with h | h <;> omega

#print axioms computes_iff_output
#print axioms run_coeff
#print axioms holeSentence_iff_dSix_eq_thirty
end
end MultiplicationBudget.UniversalQuery
