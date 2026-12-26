module

public import TensorFrontiers.TR10.Cubic.Normalize.Minor

/-! An ambient extension by all labels, and its rank bound from square-relation exactness. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Normalize

variable {ι κ : Type} [Fintype κ] [DecidableEq κ]

variable {α : Type}

def embed (p : κ → α → ℂ) (t : κ) : α ⊕ κ → ℂ := Sum.elim (p t) (fun _ => 0)

/-- One auxiliary coordinate per tetrahedron, with no choice of basis for
the space of square stresses. -/
def extend (H : Cube α) (p : κ → α → ℂ) : Cube (α ⊕ κ)
  | .inl i, .inl j, .inl k => H i j k
  | .inl i, .inl j, .inr t => p t i * p t j
  | .inl i, .inr t, .inl j => p t i * p t j
  | .inr t, .inl i, .inl j => p t i * p t j
  | _, _, _ => 0

def squareMap (p : κ → α → ℂ) (c : κ → ℂ) :
    (κ → ℂ) →ₗ[ℂ] (α → α → ℂ) where
  toFun y i j := ∑ t, c t * y t * p t i * p t j
  map_add' u v := by
    funext i j
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' a u := by
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ac_rfl

omit [DecidableEq κ] in
theorem squareMap_apply (p : κ → α → ℂ) (c y : κ → ℂ) (i j : α) :
    squareMap p c y i j = ∑ t, c t * y t * p t i * p t j := rfl

variable [Fintype α]

def evaluate (p : κ → α → ℂ) : (α → ℂ) →ₗ[ℂ] (κ → ℂ) where
  toFun x t := p t ⬝ᵥ x
  map_add' _ _ := funext fun _ => dotProduct_add _ _ _
  map_smul' _ _ := funext fun _ => dotProduct_smul _ _ _

/-- Every square relation with the indicated weights is the evaluation of
a linear form on the columns. -/
def SquareExact (p : κ → α → ℂ) (c : κ → ℂ) : Prop :=
  LinearMap.ker (squareMap p c) ≤ LinearMap.range (evaluate p)

/-- The cubic part has no contraction in a direction annihilating every column. -/
def Supported (H : Cube α) (p : κ → α → ℂ) : Prop :=
  ∀ x, (∀ t, p t ⬝ᵥ x = 0) → ∀ i j, (∑ a, x a * H a i j) = 0

def mixed (p : κ → α → ℂ) (b : κ → α) :
    ((α ⊕ κ) → (α ⊕ κ) → ℂ) →ₗ[ℂ] (κ → ℂ) where
  toFun Q t := Q (.inr t) (.inl (b t)) / p t (b t)
  map_add' _ _ := funext fun _ => add_div _ _ _
  map_smul' _ _ := by
    funext t
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc]

abbrev space (H : Cube α) (p : κ → α → ℂ) :=
  Submodule.span ℂ (Set.range (extend H p))

variable (H : Cube α) (p : κ → α → ℂ) (c : κ → ℂ)

def vertexRows (x : α → ℂ) : space H p :=
  ⟨∑ i, x i • extend H p (.inl i), Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩)⟩

def faceRows : (κ → ℂ) →ₗ[ℂ] space H p where
  toFun y :=
    ⟨∑ t, (c t * y t) • extend H p (.inr t), Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr t, rfl⟩)⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
    rfl
  map_smul' a y := by
    apply Subtype.ext
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Submodule.coe_smul_of_tower,
      Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_left_comm]

omit [DecidableEq κ] in
theorem rank_extend (he : SquareExact p c) (hp : ∀ t, p t ≠ 0) :
    Fintype.card κ ≤ finrank ℂ (space H p) := by
  choose b hb using fun k => Function.ne_iff.mp (hp k)
  let L := (mixed p b).domRestrict (space H p)
  have hrow : LinearMap.range (evaluate p) ≤ LinearMap.range L := by
    rintro _ ⟨x, rfl⟩
    refine ⟨vertexRows H p x, ?_⟩
    funext t
    change ((∑ i, x i • extend H p (.inl i)) (.inr t) (.inl (b t)) / p t (b t)) =
      p t ⬝ᵥ x
    apply (div_eq_iff (hb t)).mpr
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extend, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ac_rfl
  have hface : LinearMap.range (faceRows H p c) ≤ LinearMap.ker L := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    funext t
    change ((∑ k, (c k * y k) • extend H p (.inr k)) (.inr t) (.inl (b t)) / p t (b t)) = 0
    simp [Finset.sum_apply, extend]
  have hl : LinearMap.ker (faceRows H p c) ≤ LinearMap.ker (squareMap p c) := by
    intro y hy
    rw [LinearMap.mem_ker] at hy ⊢
    funext i j
    have hv := congrArg (fun z : space H p => z.val (.inl i) (.inl j)) hy
    change (∑ k, (c k * y k) • extend H p (.inr k)) (.inl i) (.inl j) = 0 at hv
    simpa only [squareMap_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, extend,
      mul_assoc, Pi.zero_apply] using hv
  have ha := Submodule.finrank_mono (hl.trans (he.trans hrow))
  have hd := Submodule.finrank_mono hface
  have hr := (faceRows H p c).finrank_range_add_finrank_ker
  rw [finrank_pi] at hr
  rw [← hr, ← L.finrank_range_add_finrank_ker, add_comm (finrank ℂ L.range)]
  exact Nat.add_le_add hd ha

theorem full_extend (he : SquareExact p c) (hp : ∀ t, p t ≠ 0) :
    ∃ (row : κ → α ⊕ κ) (col : κ → (α ⊕ κ) × (α ⊕ κ)),
      (sample row col (extend H p)).det ≠ 0 :=
  minor_of_dimension _ (rank_extend H p c he hp)

end TensorFrontiers.TR10.Cubic.Normalize
