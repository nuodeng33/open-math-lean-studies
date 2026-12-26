module

public import RankCompetition.NR01.TransferPrincipal
public import RankCompetition.NR01.TransferShifted

/-! A sharp lower bound for symmetric nonnegative trifactorizations
of rank-three hollow matrices with positive off-diagonal. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer.Coupling
open SpanCuts

variable {I V : Type*} [Fintype I] [Fintype V] {Q : Coupling I} {F : V → I → ℝ}

theorem Model.bound (h : Q.Model F) :
    8 * Fintype.card V ^ 2 ≤ (8 + Fintype.card I % 2) * 2^(Fintype.card I) := by
  obtain ⟨A,hs,ha⟩ := Conflicts.completion h.independent
  have hh : 4 * (univ : Finset V).card ≤ budget ((univ : Finset I).card+1) := by
    apply hs.shifted
    intro W s hc ht
    have hm := h.restrict hc ha
    have hq : (Q.principal s).q.rank = Fintype.card s := Q.full ht
    simpa using budget_equivalence.mp (hm.full_bound hq)
  simpa using budget_equivalence.mpr hh

def hollow (M : Matrix I I ℝ) (hs : ∀ i j, M i j = M j i) (hn : ∀ i j, 0 ≤ M i j) :
    Coupling I where
  q := Matrix.of fun i j => if i = j then 0 else M i j
  symm i j := by
    by_cases h : i = j
    · subst j;rfl
    simp [h,Ne.symm h,hs i j]
  diag i := by simp
  nn i j := by
    change 0 ≤ if i = j then 0 else M i j
    split
    · exact le_rfl
    exact hn _ _

variable {D : Matrix V V ℝ} {M : Matrix I I ℝ} {B : Matrix V I ℝ}

omit [Fintype V] in
lemma hollow_eq (hn : ∀ x i, 0 ≤ B x i)
    (hs : ∀ i j, M i j = M j i) (hp : ∀ i j, 0 ≤ M i j)
    (he : D = B * M * Bᵀ) (hz : ∀ x, D x x = 0) :
    (hollow M hs hp).gram B.row = D := by
  have hf (x y : V) : D x y = ∑ i, ∑ j, B x i * M i j * B y j := by
    rw [he,Matrix.mul_apply,sum_comm (f := fun i j => B x i * M i j * B y j)]
    exact sum_congr rfl fun j _ => by rw [Matrix.mul_apply,sum_mul];rfl
  have hd (x i) : B x i * M i i = 0 := by
    have hh := (hf x x).symm.trans (hz x)
    have hu (i j) : 0 ≤ B x i * M i j * B x j :=
      mul_nonneg (mul_nonneg (hn _ _) (hp _ _)) (hn _ _)
    have h₁ := (sum_eq_zero_iff_of_nonneg (fun a _ => sum_nonneg (s := univ)
      (fun b _ => hu a b))).mp hh i (mem_univ _)
    have h₂ := (sum_eq_zero_iff_of_nonneg (fun b _ => hu i b)).mp h₁ i (mem_univ _)
    exact (mul_eq_zero.mp h₂).elim id (fun h => by rw [h,zero_mul])
  ext x y
  rw [gram_eq,hf]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change B x i * (if i = j then 0 else M i j) * B y j = _
  split
  · subst j
    rw [hd,mul_zero]
  rfl

theorem symmetric_bound (hn : ∀ x i, 0 ≤ B x i)
    (hs : ∀ i j, M i j = M j i) (hp : ∀ i j, 0 ≤ M i j)
    (he : D = B * M * Bᵀ) (hz : ∀ x, D x x = 0)
    (hd : ∀ x y, x ≠ y → 0 < D x y) (hr : D.rank ≤ 3) :
    8 * Fintype.card V ^ 2 ≤ (8 + Fintype.card I % 2) * 2^(Fintype.card I) := by
  have hh := hollow_eq hn hs hp he hz
  apply Model.bound (Q := hollow M hs hp) (F := B.row)
  refine ⟨hn,?_,?_,?_⟩ <;> rw [hh] <;> assumption

end RankCompetition.NR01.Transfer.Coupling
