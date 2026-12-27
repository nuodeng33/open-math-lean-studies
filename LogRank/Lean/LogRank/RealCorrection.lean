module

public import LogRank.DefectProtocol

/-!
On a rectangular table the square of a real factorization can
lose rank. Keep the entire missing space as a quadratic term.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weighted

open ProductGrowth Masking Paired Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]

def defect (A : Matrix X Y ℝ) := dim (space A * space A) - (times A A).rank

omit [Fintype Y] in
theorem residual (A : Matrix X Y ℝ) :
    ∃ E : Space X, dim E = defect A ∧ space A*space A = space (times A A) ⊔ E := by
  obtain ⟨E,he,hd⟩ := difference (space_times A A)
  rw [space_rank] at hd
  exact ⟨E,by unfold defect; omega,he.symm⟩

omit [Fintype X] [Fintype Y] in
theorem square_space (f : X → Y → Bool) (L : Matrix X Y ℝ) :
    let V := 1 ⊔ (columns f ⊔ space L)
    let P := space L
    space (times (bitMatrix f - L) (bitMatrix f - L)) ≤ (1 ⊔ P)*V := by
  let M := bitMatrix f
  let V := 1 ⊔ (space M ⊔ space L)
  let R := (1 ⊔ space L)*V
  have hm : space M ≤ V := le_sup_left.trans le_sup_right
  have hl : space L ≤ V := le_sup_right.trans le_sup_right
  have ht : V ≤ R := (one_mul V).ge.trans (prod_le le_sup_left le_rfl)
  have he : times (M-L) (M-L) = M - (times M L + times L M - times L L) := by
    ext x y
    have hsq : M x y*M x y = M x y := by
      rcases RealMenu.binary f x y with hz|hz <;> rw [show M x y = _ from hz] <;> norm_num
    simp only [times,of_apply,Matrix.sub_apply,Matrix.add_apply]
    nlinarith only [hsq]
  have h₁ : space (times M L) ≤ R := (space_times _ _).trans
    ((mul_comm _ _).le.trans (prod_le le_sup_right hm))
  have h₂ : space (times L M) ≤ R := (space_times _ _).trans (prod_le le_sup_right hm)
  have h₃ : space (times L L) ≤ R := (space_times _ _).trans (prod_le le_sup_right hl)
  change space (times (M-L) (M-L)) ≤ R
  rw [he]
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  have hc (N : Matrix X Y ℝ) : N.col y ∈ space N := Submodule.subset_span (Set.mem_range_self _)
  exact R.sub_mem (ht (hm (hc M)))
    (R.sub_mem (R.add_mem (h₁ (hc _)) (h₂ (hc _))) (h₃ (hc _)))

omit [Fintype X] [Fintype Y] in
theorem corrected_span (A B : Matrix X Y ℝ) :
    space A ⊔ space B = space (A-B) ⊔ space B := by
  have h₁ : space A ≤ space (A-B) ⊔ space B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact Submodule.mem_sup.mpr ⟨(A-B).col y,Submodule.subset_span (Set.mem_range_self _),
      B.col y,Submodule.subset_span (Set.mem_range_self _),funext fun x => sub_add_cancel _ _⟩
  have h₂ : space (A-B) ≤ space A ⊔ space B := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact Submodule.sub_mem _ (Submodule.mem_sup_left
      (show A.col y ∈ space A from Submodule.subset_span (Set.mem_range_self _)))
      (Submodule.mem_sup_right
      (show B.col y ∈ space B from Submodule.subset_span (Set.mem_range_self _)))
  exact le_antisymm (sup_le h₁ le_sup_right) (sup_le h₂ le_sup_right)

omit [Fintype Y] in
theorem corrected (f : X → Y → Bool) (L : Matrix X Y ℝ) :
    let V := 1 ⊔ (columns f ⊔ space L)
    ∃ E, dim E = defect (bitMatrix f-L) ∧ V*V ≤ (1 ⊔ space L)*V ⊔ E := by
  let M := bitMatrix f
  let V := 1 ⊔ (space M ⊔ space L)
  let A := space (M-L)
  obtain ⟨E,hE,hq⟩ := residual (M-L)
  have he : V = 1 ⊔ (A ⊔ space L) := congrArg (1 ⊔ ·) (corrected_span _ _)
  let D := (1 ⊔ space L)*V ⊔ E
  have ht : V ≤ D := ((one_mul V).ge.trans (prod_le le_sup_left le_rfl)).trans le_sup_left
  have hp : space L*V ≤ D := (prod_le le_sup_right le_rfl).trans le_sup_left
  have hu : A ≤ V := (le_sup_left.trans le_sup_right : A ≤ 1 ⊔ (A ⊔ space L)).trans_eq he.symm
  have ha : A*A ≤ D := hq.le.trans (sup_le_sup (square_space f L) le_rfl)
  have hv : A*V ≤ D := by
    calc
      _ = A*(1 ⊔ (A ⊔ space L)) := congrArg (A * ·) he
      _ ≤ _ := by
        rw [Submodule.mul_sup,Submodule.mul_sup,mul_one,mul_comm A (space L)]
        exact sup_le (hu.trans ht) (sup_le ha ((prod_le le_rfl hu).trans hp))
  refine ⟨E,hE,?_⟩
  change V*V ≤ D
  calc
    _ = (1 ⊔ (A ⊔ space L))*V := congrArg (· * V) he
    _ ≤ _ := by
      rw [Submodule.sup_mul,Submodule.sup_mul,one_mul]
      exact sup_le ht (sup_le hv hp)

end LogRank.Weighted
