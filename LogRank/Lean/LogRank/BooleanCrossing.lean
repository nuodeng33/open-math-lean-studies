module

public import LogRank.PairedRank

/-!
Split the rank factorization into two lists. Boolean idempotence
budgets the dimensions of their mixed products on opposite sides
after the two pure parts have been removed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Matrix Finset
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

def blend (u : I → X → ℝ) (a : I → Y → ℝ) (x : X) (y : Y) : ℝ :=
  ∑ i, u i x * a i y

def pairs (u : I → X → ℝ) (v : J → X → ℝ) (p : I × J) := u p.1 * v p.2

open scoped Pointwise in
omit [Fintype X] [Fintype I] [Fintype J] in
theorem pairs_span (u : I → X → ℝ) (v : J → X → ℝ) :
    family (pairs u v) = family u * family v := by
  unfold family
  rw [Submodule.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
  exact ⟨(i,j),rfl⟩

omit [Fintype X] [Fintype Y] in
theorem blend_product (u : I → X → ℝ) (a : I → Y → ℝ)
    (v : J → X → ℝ) (b : J → Y → ℝ) (x : X) (y : Y) :
    blend (pairs u v) (pairs a b) x y = blend u a x y * blend v b x y := by
  unfold blend
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => by simp only [pairs,Pi.mul_apply]; ring

omit [Fintype X] [Fintype Y] in
theorem blend_mem (u : I → X → ℝ) (a : I → Y → ℝ) (y : Y) :
    (fun x => blend u a x y) ∈ family u := by
  have hh : (fun x => blend u a x y) = ∑ i, a i y • u i := by
    funext x
    simp only [blend,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [hh]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

def purePart (U : Space X) := U ⊔ U*U

def crossing (V U : Space X) := inc (purePart U) (V*U)

omit [Fintype X] in
theorem pure_mem {U : Space X} {w : X → ℝ} (hw : w ∈ U) :
    (fun x => (w x - w x*w x)/2) ∈ purePart U := by
  have hh : (2:ℝ)⁻¹ • (w - w*w) ∈ purePart U := Submodule.smul_mem _ _
    (Submodule.sub_mem _ ((le_sup_left : U ≤ purePart U) hw)
      ((le_sup_right : U * U ≤ purePart U) (Submodule.mul_mem_mul hw hw)))
  convert hh using 1
  funext x
  simp [div_eq_mul_inv,mul_comm]

omit [Fintype X] in
theorem crossing_eq (U W : Space X) :
    crossing (U ⊔ W) U = inc (purePart U) (U*W) := by
  unfold crossing inc purePart
  rw [Submodule.sup_mul,mul_comm W U,← sup_assoc,sup_assoc U,sup_idem]

/-- The two costs are charged to the same set of ordered pairs,
even for arbitrary real summands whose sum takes only two values. -/
theorem crossing_bound {f : X → Y → Bool}
    (u : I → X → ℝ) (a : I → Y → ℝ) (v : J → X → ℝ) (b : J → Y → ℝ)
    (he : ∀ x y, bitMatrix f x y = blend u a x y + blend v b x y) :
    crossing (family u ⊔ family v) (family u) +
      crossing (family a ⊔ family b) (family b) ≤ Fintype.card I * Fintype.card J := by
  let A := blend u a
  let B := blend v b
  let L := fun x y => (A x y - A x y*A x y)/2
  let R := fun x y => (B x y - B x y*B x y)/2
  have hl (y) : (fun x => L x y) ∈ purePart (family u) :=
    pure_mem (blend_mem u a y)
  have hr (x) : R x ∈ purePart (family b) := by
    have hm : B x ∈ family b := by
      have hh : B x = fun y => blend b v y x := by
        funext y
        simp [B,blend,mul_comm]
      rw [hh]
      exact blend_mem b v x
    exact pure_mem hm
  have h (x y) : blend (pairs u v) (pairs a b) x y = L x y + R x y := by
    rw [blend_product]
    change A x y * B x y = (A x y - A x y*A x y)/2 + (B x y - B x y*B x y)/2
    have hh : A x y + B x y = 0 ∨ A x y + B x y = 1 := by
      rw [← show bitMatrix f x y = A x y + B x y from he x y]
      exact RealMenu.binary f x y
    rcases hh with h'|h' <;> rw [show A x y = _ from eq_sub_of_add_eq h'] <;> ring
  have hx := rank_mod (pairs u v) (pairs a b) _ _ L R hl hr h
  rw [pairs_span,pairs_span,Fintype.card_prod] at hx
  rw [crossing_eq,sup_comm (family a),crossing_eq,mul_comm (family b)]
  exact hx

end LogRank.Paired
