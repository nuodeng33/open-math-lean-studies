module

public import TrialLaw

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped NNReal RealInnerProductSpace
namespace Dictionary

variable {n m : ℕ} {v : ℝ≥0} {lam : ℝ} {μ : Measure (Ambient n)}


namespace Trials
variable {q : ℕ} {T : Design m q} {V U C : Dict (Ambient n) m}

open scoped Sparse Classical

variable (T) (i j : Fin m)

def p := (supports T).real {S | i ∈ S}
def psolo := (supports T).real {{i}}
def pp := (supports T).real {S | i ∈ S ∧ j ∈ S}
def soloRate := psolo T i / p T i
def cond := pp T i j / p T i

def extra (i : Fin m) :=
  ∑ k : Fin q, if i ∈ supp T (.inr k) then T.b else 0

theorem marginal : p T i = T.a + extra T i := by
  unfold p supports table
  rw [Table.real_map (fun t => (prob_pos T t).le) _ _ (Set.to_countable _).measurableSet,
    Fintype.sum_sum_type]
  congr 1
  · simp [supp,prob]
  simp [extra,prob]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : i ∈ supp T (Sum.inr k) <;> simp [hk]

theorem solos : psolo T i = T.a := by
  unfold psolo supports table
  rw [Table.real_map (fun t => (prob_pos T t).le) _ _ (measurableSet_singleton _),
    Fintype.sum_sum_type]
  have hh (s : Fin q) : supp T (.inr s) ≠ {i} := by
    intro he
    have hl : T.L s = i := Finset.mem_singleton.mp (he ▸
      (show T.L s ∈ supp T (.inr s) by simp [supp]))
    have hr : T.R s = i := Finset.mem_singleton.mp (he ▸
      (show T.R s ∈ supp T (.inr s) by simp [supp]))
    exact T.ne s (hl.trans hr.symm)
  simp only [Set.mem_singleton_iff,hh,if_false,Finset.sum_const_zero,add_zero]
  simp [supp,prob]

theorem pair (h : i ≠ j) :
    pp T i j =
      ∑ k : Fin q, if i ∈ supp T (.inr k) ∧ j ∈ supp T (.inr k) then T.b else 0 := by
  unfold pp supports table
  rw [Table.real_map (fun t => (prob_pos T t).le) _ _ (Set.to_countable _).measurableSet,
    Fintype.sum_sum_type]
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) (zero_add _)
  swap
  · simp [prob]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : i ∈ supp T (Sum.inr k) ∧ j ∈ supp T (Sum.inr k) <;> simp [hk]
  refine Finset.sum_eq_zero fun k _ => if_neg ?_
  simp only [mem_setOf_eq,supp,Finset.mem_singleton]
  exact fun ⟨hi,hj⟩ => h (hi.trans hj.symm)

def Matched : Prop := ∀ i, extra T i ≤ T.b

theorem ratio (hm : Matched T) [NeZero q] :
    IsGreatest {r | ∃ i j : Fin m, i ≠ j ∧ cond T i j = r} (T.b/(T.a+T.b)) := by
  have lower (i : Fin m) : 0 ≤ extra T i := Finset.sum_nonneg fun k _ =>
    ite_nonneg T.bpos.le le_rfl
  have hi (i : Fin m) : 0 < p T i := by rw [marginal]; exact add_pos_of_pos_of_nonneg T.apos (lower i)
  have hp : 0 < T.a+T.b := add_pos T.apos T.bpos
  have upper (i j : Fin m) (h : i ≠ j) : cond T i j ≤ T.b/(T.a+T.b) := by
    have he : pp T i j ≤ extra T i := by
      rw [pair T i j h,extra]
      refine Finset.sum_le_sum fun k _ => ?_
      split_ifs with h h' <;> first | exact le_rfl | exact T.bpos.le | contradiction | tauto
    rw [cond,div_le_div_iff₀ (hi i) hp,marginal]
    nlinarith [mul_le_mul_of_nonneg_right he hp.le,mul_le_mul_of_nonneg_left (hm i) T.apos.le]
  refine ⟨⟨T.L 0,T.R 0,T.ne 0,le_antisymm (upper _ _ (T.ne 0)) ?_⟩,?_⟩
  · have hpp : T.b ≤ pp T (T.L 0) (T.R 0) := by
      rw [pair T _ _ (T.ne 0)]
      have hh := Finset.single_le_sum (f:=fun k : Fin q =>
        if T.L 0 ∈ supp T (.inr k) ∧ T.R 0 ∈ supp T (.inr k) then T.b else 0)
        (fun _ _ => ite_nonneg T.bpos.le le_rfl) (Finset.mem_univ 0)
      simpa only [supp,Finset.mem_insert,Finset.mem_singleton,or_true,true_or,and_self,
        ite_true] using hh
    rw [cond,div_le_div_iff₀ hp (hi _),marginal]
    nlinarith [mul_le_mul_of_nonneg_right hpp hp.le,mul_le_mul_of_nonneg_left (hm (T.L 0)) T.bpos.le]
  rintro _ ⟨i,j,h,rfl⟩
  exact upper i j h

theorem summary {S : Design m q} [NeZero q]
    (ha : T.a = S.a) (hb : T.b = S.b) (hm : Matched T) (he : ∀ i, extra T i = extra S i) :
    (∀ i, p T i = p S i ∧ soloRate T i = soloRate S i) ∧
    ∃ r, IsGreatest {r | ∃ i j : Fin m, i ≠ j ∧ cond T i j = r} r ∧
         IsGreatest {r | ∃ i j : Fin m, i ≠ j ∧ cond S i j = r} r := by
  have hs : Matched S := fun i => by rw [← he,← hb]; exact hm i
  exact ⟨fun i => by simp [soloRate,solos,marginal,ha,he],
    _,ratio T hm,by rw [ha,hb]; exact ratio S hs⟩

end Trials
end Dictionary
