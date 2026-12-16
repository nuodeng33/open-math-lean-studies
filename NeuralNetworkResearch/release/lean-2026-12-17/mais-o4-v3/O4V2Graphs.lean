import O4V2Assembly
import Mathlib.Algebra.MvPolynomial.Monad
/-! Compile the two selected roots to singleton graphs. This is an interface
for verified exact computation on algebraic-number encodings, not a replacement
for the positive-witness trace table. -/
open scoped Classical
open Set SignType MvPolynomial
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
namespace MAIS.O4.V2.Graph
noncomputable section
open O4FirstCap
variable {n m : ℕ} {q c z : ℝ} {t : Table}

def substT {ι : Type} (v : Inputs → MvPolynomial ι ℚ) : Table → SignTree ι Bool
  | .leaf b => .leaf b
  | .test p k => .test (bind₁ v p) fun s => substT v (k s)

theorem run_subst {ι : Type} (v : Inputs → MvPolynomial ι ℚ) (x : ι → ℝ) (t : Table) :
    (substT v t).run x = t.run (fun i => aeval x (v i)) := by
  induction t with
  | leaf => rfl
  | test p k ih => rw [substT,SignTree.run_test,SignTree.run_test,aeval_bind₁,ih]

def triple {ι : Type} (q h y : MvPolynomial ι ℚ) : Inputs → MvPolynomial ι ℚ
  | none => y
  | some false => q
  | some true => h

theorem run_triple {ι : Type} (q h y : MvPolynomial ι ℚ) (x : ι → ℝ) (t : Table) :
    (substT (triple q h y) t).run x = t.run (input (aeval x q) (aeval x h) (aeval x y)) := by
  rw [run_subst]
  congr 1
  funext i
  rcases i with _|(_|_) <;> rfl

def least (t : Table) : Table :=
  (Formula.and (.ofSignTree t)
    (.not (.exists_ (.and (.atom (X (.some none) - X none) 1)
      (.ofSignTree (substT (triple (X (.some (.some false))) (X (.some (.some true))) (X none)) t)))))).eliminate

theorem least_iff (t : Table) (q c z : ℝ) :
    (least t).run (input q c z) = true ↔ IsLeast {y | t.run (input q c y) = true} z := by
  simp only [least,Formula.eliminate_correct,Formula.Holds,Formula.holds_ofSignTree,
    map_sub,aeval_X,sign_eq_one_iff,run_triple,sub_pos]
  change (t.run (input q c z) = true ∧ ¬∃ y : ℝ, y < z ∧ t.run (input q c y) = true) ↔ _
  constructor
  · rintro ⟨h,hh⟩; exact ⟨h,fun x hx => le_of_not_gt fun ht => hh ⟨x,ht,hx⟩⟩
  · exact fun h => ⟨h.1,fun ⟨_,hx,hv⟩ => hx.not_ge (h.2 hv)⟩

def loss (t : Table) : Table :=
  least (substT (triple (X (.some false)) (X (.some true)^2) (X none)) t)

theorem loss_iff (ht : Correct n m t) (hq : 0 < q) (hq' : q < 1) (hc : c ∈ Icc (0:ℝ) 1) :
    (loss t).run (input q c z) = true ↔ z = frontier m n (1-q) c := by
  rw [loss,least_iff]
  have hh : c^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [hc.1,hc.2]⟩
  have ht' (y : ℝ) :
      (substT (triple (X (.some false)) (X (.some true)^2) (X none)) t).run (input q c y) = true ↔
      frontier m n (1-q) c ≤ y := by
    rw [run_triple,map_pow,aeval_X,aeval_X,aeval_X]
    change t.run (input q (c^2) y) = true ↔ _
    rw [ht hq hq' hh,Real.sqrt_sq hc.1]
  simp_rw [ht']
  change IsLeast (Ici (frontier m n (1-q) c)) z ↔ _
  exact ⟨fun h => h.unique isLeast_Ici,fun e => by rw [e]; exact isLeast_Ici⟩

def capAt (t : Table) : Table :=
  least (Formula.and (.not (.atom (X none) (-1))) (.and (.not (.atom (X none-1) 1))
    (.ofSignTree (substT (triple (X (.some false)) (X none^2) (X (.some true))) t)))).eliminate

theorem capAt_iff (ht : Correct n m t) (hm : n ≤ m) (hq : 0 < q) (hq' : q < 1) :
    (capAt t).run (input q (frontier m n (1-q) 1) z) = true ↔ IsLeast (Rank.meeting m n (1-q)) z := by
  rw [capAt,least_iff]
  apply iff_of_eq; congr 1
  ext x
  simp only [Set.mem_setOf_eq,Formula.eliminate_correct,Formula.Holds,Formula.holds_ofSignTree,
    run_triple,aeval_X,map_sub,map_one,map_pow,sign_eq_neg_one_iff,sign_eq_one_iff,sub_pos,not_lt]
  change (0 ≤ x ∧ x ≤ 1 ∧ t.run (input q (x^2) (frontier m n (1-q) 1)) = true) ↔ _
  constructor
  · rintro ⟨hx,hx',ht'⟩
    rw [ht hq hq' (show x^2 ∈ Icc (0:ℝ) 1 from ⟨sq_nonneg _,by nlinarith⟩),Real.sqrt_sq hx] at ht'
    exact ⟨⟨hx,hx'⟩,le_antisymm ht' (frontier_antitone hm (by linarith) (by linarith) hx hx')⟩
  · rintro ⟨⟨hx,hx'⟩,he⟩
    refine ⟨hx,hx',?_⟩
    rw [ht hq hq' (show x^2 ∈ Icc (0:ℝ) 1 from ⟨sq_nonneg _,by nlinarith⟩),Real.sqrt_sq hx,he]

def cap (t : Table) : Table :=
  (Formula.exists_ (.and
    (.ofSignTree (substT (triple (X (.some (.some false))) 1 (X none)) (loss t)))
    (.ofSignTree (substT (triple (X (.some (.some false))) (X none) (X (.some none))) (capAt t))))).eliminate

theorem cap_iff (ht : Correct n m t) (hm : n ≤ m) (hq : 0 < q) (hq' : q < 1) :
    (cap t).run (input q c z) = true ↔ IsLeast (Rank.meeting m n (1-q)) z := by
  simp only [cap,Formula.eliminate_correct,Formula.Holds,Formula.holds_ofSignTree,run_triple,aeval_X,map_one]
  change (∃ y : ℝ, (loss t).run (input q 1 y) = true ∧ (capAt t).run (input q y z) = true) ↔ _
  simp_rw [loss_iff ht hq hq' (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)]
  rw [exists_eq_left,capAt_iff ht hm hq hq']

theorem algebraic (ha : IsAlgebraic ℚ q) (hb : IsAlgebraic ℚ c)
    (he : ∀ y, t.run (input q c y) = true ↔ y = z) : IsAlgebraic ℚ z := by
  have hf : {y : ℝ | t.run (input q c y) = true}.Finite :=
    (Set.finite_singleton z).subset fun x hx => (he x).mp hx
  exact Select.algebraic_finiteValues t (pair q c) (by rintro (_|_) <;> assumption)
    ((mem_finiteValues_iff t (pair q c) hf z).mpr ((he _).mpr rfl))

#print axioms least_iff
#print axioms loss_iff
#print axioms cap_iff
#print axioms algebraic
end
end MAIS.O4.V2.Graph
