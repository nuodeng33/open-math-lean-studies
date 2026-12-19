module

public import RareWeights

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace Classical
namespace Dictionary.Rare
variable {t l : ℕ}


def rate (i : Atom t l) : ℝ :=
  (distribution t l).real {x | i ∈ support x}
def pairRate (i j : Atom t l) : ℝ :=
  (distribution t l).real {x | i ∈ support x ∧ j ∈ support x}
def cond (i j : Atom t l) := pairRate i j / rate i

theorem rate_formula (ht : 2 ≤ t) (hl : 1 ≤ l) (i : Atom t l) :
    rate i = p (.inl i) + ∑ g : Fin t, if i ∈ support (.inr g) then b t l else 0 := by
  rw [rate,distribution,Table.real_law (fun x => (prob_pos ht hl x).le), Fintype.sum_sum_type]
  congr 1
  · simp [support]
  simp only [Set.mem_ofPred_eq, p]
  refine Finset.sum_congr rfl ?_
  intro g _
  by_cases H : i ∈ support (.inr g) <;> simp [H]

theorem pair_formula (ht : 2 ≤ t) (hl : 1 ≤ l) (i j : Atom t l) (h : i ≠ j) :
    pairRate i j = ∑ g : Fin t,
        if i ∈ support (.inr g) ∧ j ∈ support (.inr g) then b t l else 0 := by
  rw [pairRate,distribution,Table.real_law (fun x => (prob_pos ht hl x).le),
    Fintype.sum_sum_type]
  refine Eq.trans (congrArg₂ (· + ·) ?_ ?_) (zero_add _)
  · refine Finset.sum_eq_zero fun q _ => if_neg ?_
    simp only [mem_setOf_eq,support,Finset.mem_singleton]
    exact fun ⟨hi,hj⟩ => h (hi.trans hj.symm)
  simp only [Set.mem_ofPred_eq, p]
  refine Finset.sum_congr rfl ?_
  intro g _
  by_cases H : i ∈ support (.inr g) ∧ j ∈ support (.inr g) <;> simp [H]

theorem rates (ht : 2 ≤ t) (hl : 1 ≤ l) :
    rate (center : Atom t l) = a t l + t*b t l ∧
    (∀ (g : Fin t) (j : Fin l), rate (partner g j) = t*b t l) ∧
    (∀ g : Fin t, rate (extra g : Atom t l) = c t l) := by
  refine ⟨?_,fun g j => ?_,fun g => ?_⟩
  · simp [rate_formula ht hl,support,center,p]
  · rw [rate_formula ht hl]
    simp [partner_mem,p,partner]
    <;> ring
  simp [rate_formula ht hl,support,extra,center,partner,p]

theorem rate_lb (ht : 2 ≤ t) (hl : 1 ≤ l) (i : Atom t l) :
    (t:ℝ)*b t l ≤ rate i := by
  obtain ⟨h1,h2,h3⟩ := rates ht hl
  rcases i with i|g
  · rcases i with _|⟨g,j⟩
    · exact le_trans (le_add_of_nonneg_left (a_bound t l).1.le) h1.ge
    exact (h2 g j).ge
  refine le_trans ?_ ((c_bound ht hl).trans (h3 g).ge)
  have hp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hq : (0:ℝ) < l := by exact_mod_cast hl
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  unfold b
  field_simp
  <;> nlinarith

theorem marginal_min (ht : 2 ≤ t) (hl : 1 ≤ l) (i : Atom t l) :
    1/(4*(width t l:ℝ)) ≤ rate i := by
  have hp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hq : (0:ℝ) < l := by exact_mod_cast hl
  refine le_trans ?_ (rate_lb ht hl i)
  unfold b width
  push_cast
  field_simp
  <;> nlinarith

theorem pair_le (ht : 2 ≤ t) (hl : 1 ≤ l) (i j : Atom t l) (h : i ≠ j) :
    pairRate i j ≤ b t l := by
  have hc (q : Atom t l) (g g' : Fin t) (h1 : q ∈ support (.inr g))
      (h2 : q ∈ support (.inr g')) (hn : g ≠ g') : q = center := by
    rcases q with a|d
    · rcases a with _|⟨x,y⟩
      · rfl
      exact (hn (((partner_mem g x y).mp h1).symm.trans ((partner_mem g' x y).mp h2))).elim
    simp [support,center,partner] at h1
  rw [pair_formula ht hl i j h]
  by_cases hh : ∃ g : Fin t, i ∈ support (.inr g) ∧ j ∈ support (.inr g)
  · obtain ⟨g,hg⟩ := hh
    rw [Finset.sum_eq_single g,if_pos hg]
    · intro g' _ hn
      exact if_neg fun ⟨hi,hj⟩ => h ((hc i g' g hi hg.1 hn).trans (hc j g' g hj hg.2 hn).symm)
    simp
  rw [Finset.sum_eq_zero (fun g _ => if_neg (fun he => hh ⟨g,he⟩))]
  exact (b_pos ht hl).le

theorem cooccurrence (ht : 2 ≤ t) (hl : 1 ≤ l) :
    (∀ i j : Atom t l, i ≠ j → cond i j ≤ 1/(t:ℝ)) ∧
    (∃ i j : Atom t l, i ≠ j ∧ cond i j = 1/(t:ℝ)) := by
  have hp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hb := b_pos ht hl
  constructor
  · intro i j h
    unfold cond
    have hr := (mul_pos hp hb).trans_le (rate_lb ht hl i)
    rw [div_le_div_iff₀ hr hp,one_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left (pair_le ht hl i j h) hp.le).trans (rate_lb ht hl i)
  let g : Fin t := ⟨0,by omega⟩
  let j : Fin l := ⟨0,hl⟩
  have hn : partner g j ≠ center := by simp [partner,center]
  refine ⟨partner g j,center,hn,?_⟩
  rw [cond,pair_formula ht hl _ _ hn,(rates ht hl).2.1]
  have hc (h : Fin t) : (center:Atom t l) ∈ support (.inr h) := by simp [support]
  simp [partner_mem,hc]
  <;> field_simp

#print axioms marginal_min
#print axioms cooccurrence
end Dictionary.Rare
