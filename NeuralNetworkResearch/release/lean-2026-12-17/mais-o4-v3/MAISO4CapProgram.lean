import MAISO4LocalProgram
/-! # Projection at a specified loss in the original network
The sign program tests the squared coherence guards, including zero
columns. There is no square-root oracle in the compiled formula. -/
open scoped BigOperators Classical Topology
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
namespace MAIS.O4.Select
noncomputable section
variable {ι : Type} {m n : ℕ}

open O4FirstCap Rank Set

theorem gram_nonneg (W : Net n m) (i : Fin m) :
    0 ≤ (W.transpose * W) i i := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem gram_squared {c : ℝ} (hc : 0 ≤ c) (W : Net n m) :
    gramCap W c ↔ ∀ i j, i ≠ j → ((W.transpose * W) i j)^2 ≤
      c^2 * (W.transpose * W) i i * (W.transpose * W) j j := by
  unfold gramCap
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,mul_pow,
    Real.sq_sqrt (gram_nonneg _ _),Real.sq_sqrt (gram_nonneg _ _)]

def capProgram (c : E ι) (v : V n m → E ι) : Formula ι :=
  let g := E.gram (fun i j => v (.inl (i,j)))
  .allFinite fun i => .allFinite fun j =>
    if i=j then .constant true else ((g i j).power 2).le (c.power 2 * g i i * g j j)

theorem capProgram_correct (x : ι → ℝ) {c : E ι} (hc : 0 ≤ E.val x c)
    (v : V n m → E ι) :
    (capProgram c v).Holds x ↔ gramCap (matrix (E.val x ∘ v)) (E.val x c) := by
  rw [capProgram, gram_squared hc]
  simp only [Formula.holds_allFinite]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  by_cases h : i=j
  · simp [h,Formula.Holds]
  · rw [if_neg h,E.le_iff, E.val_power,E.val_mul,E.val_mul,E.val_power]
    simp [h,E.gram,matrix,Matrix.mul_apply]

def hit (n m : ℕ) (s c z : ι) : Formula ι :=
  someTuple (A:=V n m) <|
    let v : V n m → E (V n m ⊕ ι) := fun i => .var (.inl i)
    .and (capProgram (.var (.inr c)) v) ((program (.var (.inr s)) v).eq (.var (.inr z)))

theorem hit_iff (n m : ℕ) (x : ι → ℝ) {s c : ι}
    (hs : 0 ≤ x s) (hu : x s ≤ 1) (hc : 0 ≤ x c) (z : ι) :
    (hit n m s c z).Holds x ↔ x z ∈ attainableRisk m n (x s) (x c) := by
  rw [hit,someTuple_iff]
  have h (u : V n m → ℝ) := fun (i : ι) => show
    E.val (Sum.elim u x) (E.var (.inr i)) = x i from E.val_var _ _
  have g (u : V n m → ℝ) :
      E.val (Sum.elim u x) ∘ (fun i => E.var (.inl i)) = u := by funext i; simp
  have step (u : V n m → ℝ) :
    let v : V n m → E (V n m ⊕ ι) := fun i => .var (.inl i)
    (Formula.and (capProgram (.var (.inr c)) v)
       ((program (.var (.inr s)) v).eq (.var (.inr z)))).Holds (Sum.elim u x) ↔
      gramCap (matrix u) (x c) ∧ cost (x s) u = x z := by
    have hs' := hs.trans_eq (h u s).symm
    have hu' := (h u s).trans_le hu
    have hc' := hc.trans_eq (h u c).symm
    dsimp only
    rw [Formula.Holds, capProgram_correct _ hc',E.eq_iff,program_correct _ hs' hu',g,h,h,h]
  simp_rw [step]
  constructor
  · rintro ⟨u,hc',he⟩
    exact ⟨matrix u,bias u,hc',he.symm⟩
  · rintro ⟨W,b,hcap,he⟩
    exact ⟨pack W b,hcap,he.symm⟩

def reach (n m : ℕ) (s c z : ι) : Formula ι :=
  .and ((0 : E ι).le (.var c)) (.and ((E.var c).le 1) (hit n m s c z))

theorem reach_iff (n m : ℕ) (x : ι → ℝ) {s : ι}
    (hs : 0 ≤ x s) (hu : x s ≤ 1) (c z : ι) :
    (reach n m s c z).Holds x ↔ x c ∈ Icc (0:ℝ) 1 ∧
      x z ∈ attainableRisk m n (x s) (x c) := by
  simp only [reach,Formula.Holds,E.le_iff,E.val_zero,E.val_one,E.val_var,mem_Icc,and_assoc]
  exact and_congr_right fun hc => and_congr_right fun _ => hit_iff n m x hs hu hc z

theorem reach_meeting (hm : n ≤ m) (x : ι → ℝ) {s : ι}
    (hs : 0 ≤ x s) (hu : x s < 1) {z : ι} (hz : x z = frontier m n (x s) 1)
    (c : ι) :
    (reach n m s c z).Holds x ↔ x c ∈ meeting m n (x s) := by
  rw [reach_iff n m x hs hu.le c z, hz]
  constructor
  · rintro ⟨hc,W,b,hcap,he⟩
    exact ⟨hc,le_antisymm ((cap_lower hcap b).trans_eq he.symm)
      (frontier_antitone hm hs hu.le hc.1 hc.2)⟩
  · rintro ⟨hc,he⟩
    obtain ⟨W,b,hcap,h⟩ := attainment n m hs hu hc.1 hc.2
    exact ⟨hc,W,b,hcap,(h.trans he).symm⟩

def critical (n m : ℕ) (s c z : ι) : Formula ι :=
  .and (reach n m s c z) (.forall_ (implies (reach n m (.some s) none (.some z))
    ((E.var (.some c)).le (E.var none))))

theorem forall_iff (x : ι → ℝ) (p : Formula (Option ι)) :
    p.forall_.Holds x ↔ ∀ r : ℝ, p.Holds (fun i => Option.elim i r x) := by
  simp [Formula.forall_,Formula.Holds]

theorem critical_iff (hm : n ≤ m) (x : ι → ℝ) {s : ι}
    (hs : 0 ≤ x s) (hu : x s < 1) {z : ι} (hz : x z = frontier m n (x s) 1)
    (c : ι) :
    (critical n m s c z).Holds x ↔ IsLeast (meeting m n (x s)) (x c) := by
  rw [critical, Formula.Holds,reach_meeting hm x hs hu hz c]
  rw [forall_iff]
  apply and_congr_right
  intro _
  change _ ↔ ∀ ⦃r : ℝ⦄, r ∈ meeting m n (x s) → x c ≤ r
  apply forall_congr'
  intro r
  rw [implies_iff,reach_meeting hm (fun i => Option.elim i r x) (s:=some s)
    (z:=some z) hs hu hz none,E.le_iff,E.val_var,E.val_var]
  rfl

#print axioms gram_squared
#print axioms hit_iff
#print axioms critical_iff

end
end MAIS.O4.Select
