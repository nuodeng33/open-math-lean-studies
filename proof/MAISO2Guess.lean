module

public import O2PalomarNumerals

public import MAISO2Threshold

@[expose] public section

/-! The one-variable guessing problem as an actual instance of T2.
Graph, CPT row, mask and observation are singletons. The profile list
is precisely (identity, constant false, constant true, flip). -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.O2.Scalar
noncomputable section
open MAIS.O2.Radius MAIS.O2.Sparse

variable {x y t a c δ B : ℝ}

abbrev ScalarRows : Unit → Type := fun _ => Unit
abbrev Theta := Table Unit
def coord (u : Theta) :=
  letI : (1 + 1 : ℕ).AtLeastTwo := o2RealTwoWitness
  2*u.val () - 1

def interval (B : ℝ) : Family ScalarRows :=
  fun _ => {u | coord u ∈ Icc (-B) B}

def guess : MatrixData ScalarRows (Fin 4) ScalarRows :=
  fun _ u _ j _ => Example.advantage (u.val ()) j

def θ (x : ℝ) (h : x ∈ Icc (-1:ℝ) 1) : Theta :=
  ⟨fun _ => (x+1)/2,fun _ => by change 0 ≤ (x+1)/2; linarith [h.1],
    fun _ => by change (x+1)/2 ≤ 1; linarith [h.2]⟩

theorem coord_θ (h : x ∈ Icc (-1:ℝ) 1) : coord (θ x h) = x := by
  simp only [coord,θ]; ring

theorem guess_continuous : smoothRows guess := by
  intro i b j w
  simp_rw [guess,Example.advantages]
  have hc : Continuous (fun x : Theta => x.val ()) :=
    (continuous_apply _).comp continuous_subtype_val
  fin_cases j <;> simp
  · exact (continuous_const.mul hc).sub continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const.sub (continuous_const.mul hc)

theorem interval_compact (B : ℝ) (i : Unit) : IsCompact (interval B i) := by
  have hc : Continuous (fun x : Theta => x.val ()) :=
    (continuous_apply _).comp continuous_subtype_val
  have h : Continuous coord := (continuous_const.mul hc).sub continuous_const
  exact (isClosed_Icc.preimage h).isCompact

theorem interval_active (hb : 0 ≤ B) : active (interval B) := by
  refine ⟨(),θ 0 (by norm_num),?_⟩
  change coord _ ∈ Icc _ _
  rw [coord_θ]
  exact ⟨neg_nonpos.mpr hb,hb⟩

theorem guess_limit (hb : 0 ≤ B) (hd : 0 ≤ δ) :
    IsGreatest (floorSet (interval B) guess δ) (F (interval B) guess δ) ∧
    ∀ ζ ∈ Ico (0:ℝ) (1/2),
      (∀ n, F (interval B) guess δ ≤ R (experiment (interval B) guess δ) ζ n) ∧
      Tendsto (R (experiment (interval B) guess δ) ζ) atTop (𝓝 (F (interval B) guess δ)) :=
  theorem2 (interval_compact _) (interval_active hb) guess_continuous hd

def slope (q : Fin 4 → ℝ) := q 0 - q 3
def shift (q : Fin 4 → ℝ) := q 2 - q 1

theorem range_bound {q : Fin 4 → ℝ} (hq : q ∈ stdSimplex ℝ (Fin 4)) :
    |slope q|+|shift q| ≤ 1 := by
  have h := hq.2
  simp [Fin.sum_univ_succ] at h
  unfold slope shift
  exact (add_le_add (abs_sub _ _) (abs_sub _ _)).trans
    (by simp_rw [abs_of_nonneg (hq.1 _)]; linarith)

theorem threshold_task (t : ℝ) :
    ∃ q ∈ stdSimplex ℝ (Fin 4), slope q = 1/(1+|t|) ∧ shift q = -t/(1+|t|) := by
  refine ⟨![1/(1+|t|),max 0 t/(1+|t|),max 0 (-t)/(1+|t|),0],⟨?_,?_⟩,?_,?_⟩
  · intro i; fin_cases i <;> simp <;> positivity
  · simp [Fin.sum_univ_succ]
    rcases le_total 0 t with ht|ht
    · rw [max_eq_right ht,max_eq_left (neg_nonpos.mpr ht),abs_of_nonneg ht]; field_simp; ring
    · rw [max_eq_left ht,max_eq_right (neg_nonneg.mpr ht),abs_of_nonpos ht,zero_div,zero_add,←one_div,←add_div,div_self (by linarith)]
  · simp [slope]
  · change max 0 (-t)/(1+|t|) - max 0 t/(1+|t|) = -t/(1+|t|)
    rw [←sub_div]
    congr 1
    rcases le_total 0 t with ht|ht
    · rw [max_eq_right ht,max_eq_left (neg_nonpos.mpr ht)]; ring
    · rw [max_eq_left ht,max_eq_right (neg_nonneg.mpr ht)]; ring

def two (u v : Theta) : Family ScalarRows := fun _ => {u,v}

theorem two_small (u v : Theta) : small (two u v) := fun _ => ⟨u,v,le_rfl⟩
theorem two_active (u v : Theta) : active (two u v) := ⟨(),u,by simp [two]⟩

theorem one_regret (q : Fin 4 → ℝ) (u : Theta) (p : Unit → ℝ) :
    r (advantage guess () q () u) p =
    scalarRegret (slope q*coord u + shift q) (p ()) := by
  have he : advantage guess () q () u () = slope q*coord u + shift q := by
    simp [advantage,guess,Example.advantages,slope,shift,coord,Fin.sum_univ_succ]
    ring
  simp [r,he,scalarRegret]

#print axioms guess_limit
#print axioms threshold_task
#print axioms one_regret

end
end MAIS.O2.Scalar
