module

public import Extensions.MultiplicationUniversalQuery
public import MatrixCertificates.DegreeSixAlgebraic
import all Extensions.MultiplicationUniversalQuery

/-! Semantics of both free-center and fixed rational open boxes at
arbitrary budgets. High coefficient equations impose only the final
degree, including the case of a nonzero constant at degree zero. -/
@[expose] public section
namespace MultiplicationBudget.UniversalQuery

open Polynomial MultiplicationBudget.Normal AlgebraicBoundary
noncomputable section

def program (m : ℕ) (w : Weights 1 m) : ℝ[X] := run [X] m w

def slots (m : ℕ) (w : Weights 1 m) : ℕ → ℝ :=
  runCoeffs [fun j => if j = 1 then 1 else 0] m w

def Exact (m r : ℕ) (w : Weights 1 m) : Prop :=
  r ≤ 2^m ∧ slots m w r ≠ 0 ∧ ∀ j : Fin (2^m+1), r < j.val → slots m w j = 0

def BoxMiss (m r : ℕ) (y : Fin (r+1) → ℝ) (δ : ℝ) : Prop :=
  ¬ ∃ w : Weights 1 m, Exact m r w ∧
    ∀ i, y i - slots m w i < δ ∧ slots m w i - y i < δ

def FreeBox (m r : ℕ) : Prop :=
  ∃ (y : Fin (r+1) → ℝ) (δ : ℝ), y (Fin.last r) ≠ 0 ∧ 0 < δ ∧ BoxMiss m r y δ

def RationalBox (m r : ℕ) : Prop :=
  ∃ (y : Fin (r+1) → ℚ) (δ : ℚ), y (Fin.last r) ≠ 0 ∧ 0 < δ ∧
    BoxMiss m r (fun i => (y i:ℝ)) δ

variable {m r : ℕ}

theorem slots_eq (m : ℕ) (w : Weights 1 m) :
    slots m w = (program m w).coeff := by
  have hx : ((Polynomial.X : ℝ[X]).coeff : ℕ → ℝ) = fun j => if j=1 then 1 else 0 :=
    funext fun _ => coeff_X
  unfold slots program
  rw [run_coeff,List.map_cons,List.map_nil,hx]

theorem program_iff (m : ℕ) (p : ℝ[X]) :
    (∃ n ≤ m, Computes (inputs ℝ) n p) ↔ ∃ w : Weights 1 m, program m w = p := by
  rw [inputs_eq]
  constructor
  · rintro ⟨n,hn,h⟩
    exact (computes_iff_run [Polynomial.X] m p).mp (pad h hn)
  · intro h
    exact ⟨m,le_rfl,(computes_iff_run [Polynomial.X] m p).mpr h⟩

theorem program_bound (w : Weights 1 m) : (program m w).natDegree ≤ 2^m := by
  have h := (computes_iff_run [Polynomial.X] m _).mpr ⟨w,rfl⟩
  simpa only [mul_one,program] using
    remaining_bound h 1 (fun v hv => by simpa using compatible_start.span_degree_le hv)

theorem exact_iff (w : Weights 1 m) : Exact m r w ↔
    (program m w).natDegree = r ∧ (program m w).coeff r ≠ 0 := by
  rw [Exact,slots_eq]
  constructor
  · rintro ⟨_,hl,hi⟩
    refine ⟨le_antisymm ?_ (le_natDegree_of_ne_zero hl),hl⟩
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rcases le_or_gt j (2^m) with h|h
    · exact hi ⟨j,by omega⟩ hj
    · exact coeff_eq_zero_of_natDegree_lt ((program_bound w).trans_lt h)
  · rintro ⟨he,h⟩
    exact ⟨he.symm.trans_le (program_bound w),h,fun _ hj =>
      coeff_eq_zero_of_natDegree_lt (he.trans_lt hj)⟩

theorem slots_image (v : Fin (r+1) → ℝ) :
    v ∈ exactOutputs m r ↔ ∃ w : Weights 1 m, Exact m r w ∧ ∀ i, v i = slots m w i := by
  constructor
  · rintro ⟨hn,p,n,hm,hp,hd,h⟩
    obtain ⟨w,rfl⟩ := (program_iff m p).mp ⟨n,hm,hp⟩
    refine ⟨w,(exact_iff w).mpr ⟨hd,?_⟩,?_⟩
    · exact (h (Fin.last r)).symm.trans_ne hn
    · simpa only [slots_eq] using h
  · rintro ⟨w,he,h⟩
    obtain ⟨n,hn,hp⟩ := (program_iff m _).mpr ⟨w,rfl⟩
    obtain ⟨hd,hl⟩ := (exact_iff w).mp he
    simp only [slots_eq] at h
    exact ⟨(h (Fin.last r)).trans_ne hl,program m w,n,hn,hp,hd,h⟩

theorem box_iff (y : Fin (r+1) → ℝ) {δ : ℝ} (hd : 0 < δ) :
    BoxMiss m r y δ ↔ ∀ v ∈ exactOutputs m r, δ ≤ dist y v := by
  constructor
  · intro hm v hv
    obtain ⟨w,he,h⟩ := (slots_image v).mp hv
    apply le_of_not_gt
    intro he'
    apply hm
    refine ⟨w,he,fun i => ?_⟩
    have hb := (dist_pi_lt_iff hd).mp he' i
    rw [Real.dist_eq,abs_lt,h] at hb
    exact ⟨hb.2,by linarith [hb.1]⟩
  · rintro h ⟨w,he,hw⟩
    let v : Fin (r+1) → ℝ := fun i => slots m w i
    apply (h v ((slots_image v).mpr ⟨w,he,fun _ => rfl⟩)).not_gt
    apply (dist_pi_lt_iff hd).mpr
    intro i
    rw [Real.dist_eq,abs_lt]
    exact ⟨by dsimp [v]; linarith [(hw i).2],(hw i).1⟩

theorem freeBox_iff (m r : ℕ) : FreeBox m r ↔ ¬ DenseAt m r := by
  constructor
  · rintro ⟨y,δ,hn,hd,hm⟩ h
    obtain ⟨v,hv,hlt⟩ := Metric.mem_closure_iff.mp (h y hn) δ hd
    exact ((box_iff y hd).mp hm v hv).not_gt hlt
  · intro h
    unfold DenseAt at h
    push Not at h
    obtain ⟨y,hn,h⟩ := h
    rw [Metric.mem_closure_iff] at h
    push Not at h
    obtain ⟨δ,hd,h⟩ := h
    exact ⟨y,δ,hn,hd,(box_iff y hd).mpr h⟩

theorem rationalBox_iff (m r : ℕ) : RationalBox m r ↔ FreeBox m r := by
  constructor
  · rintro ⟨y,δ,hn,hd,h⟩
    exact ⟨_,_,by exact_mod_cast hn,by exact_mod_cast hd,h⟩
  rintro ⟨y,δ,hn,hd,h⟩
  have hsep := (box_iff y hd).mp h
  let b := min δ |y (Fin.last r)| / 4
  have hb : 0 < b := by
    exact div_pos (lt_min hd (abs_pos.mpr hn)) (by norm_num)
  have be : 4*b ≤ δ := by unfold b; linarith [min_le_left δ |y (Fin.last r)|]
  have bl : 4*b ≤ |y (Fin.last r)| := by unfold b; linarith [min_le_right δ |y (Fin.last r)|]
  choose q hlo hhi using fun i => exists_rat_btwn (show y i-b < y i+b by linarith)
  let z : Fin (r+1) → ℝ := fun i => q i
  have he : dist y z < b := by
    apply (dist_pi_lt_iff hb).mpr
    intro i
    rw [Real.dist_eq,abs_lt]
    dsimp [z]
    constructor <;> linarith [hlo i,hhi i]
  obtain ⟨ρ,hp,hb'⟩ := exists_rat_btwn hb
  refine ⟨q,ρ,?_,by exact_mod_cast hp,(box_iff z hp).mpr ?_⟩
  · intro hz
    have ha := (dist_pi_lt_iff hb).mp he (Fin.last r)
    simp only [Real.dist_eq,z,hz,Rat.cast_zero,sub_zero] at ha
    linarith
  · intro v hv
    linarith [dist_triangle y z v,hsep v hv]

theorem six_query : FreeBox 6 32 ↔ holeSentence := by
  rw [freeBox_iff,holeSentence_iff_not_dense]
  simp only [DenseAt,SixDenseAt,exact_of_positive (show 0 < 32 by decide)]
  rfl

end
end MultiplicationBudget.UniversalQuery
