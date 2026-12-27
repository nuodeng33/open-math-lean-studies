module

public import RankCompetition.NR01.SharedCover

/-!
If a single factorization exists, the same left factor gives a connected set containing every tested order. The right factors move inside a convex set of nonnegative coefficients with nonzero output columns.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition StructureCompetition.SemiGeometry StructureCompetition.RealProjection Set Topology
open scoped Classical

namespace RankCompetition.NR01.Shared

variable {n j r : ℕ}

abbrev Left (n r : ℕ) := Fin n → Fin r → ℝ
abbrev Right (n j r : ℕ) := Fin r → Slot n j → ℝ

def mix (D : Left n r) (a : Right n j r) : Data n j :=
  fun l i => ∑ k, D i k * a k l

def good (D : Left n r) (j : ℕ) : Set (Right n j r) :=
  {a | (∀ k l, 0 ≤ a k l) ∧ ∀ l, mix D a l ≠ 0}

theorem mix_nonneg {D : Left n r} (hd : ∀ i k, 0 ≤ D i k) {a : Right n j r}
    (h : a ∈ good D j) (l : Slot n j) (i : Fin n) : 0 ≤ mix D a l i :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hd i k) (h.1 k l)

theorem convex_good {D : Left n r} (hd : ∀ i k, 0 ≤ D i k) (j : ℕ) :
    Convex ℝ (good D j) := by
  intro a ha b hb u v hu hv he
  refine ⟨fun k l => add_nonneg (mul_nonneg hu (ha.1 k l)) (mul_nonneg hv (hb.1 k l)),?_⟩
  intro l hh
  have hz (i : Fin n) : u * mix D a l i + v * mix D b l i = 0 := by
    rw [mix,mix,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Eq.trans ?_ (congrFun hh i)
    unfold mix
    apply Finset.sum_congr rfl
    intro k _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  by_cases h : 0 < u
  · apply ha.2 l
    funext i
    have hk := mul_nonneg hv (mix_nonneg hd hb l i)
    change mix D a l i = 0
    exact le_antisymm (by by_contra! ht; linarith only [hz i,hk,mul_pos h ht])
      (mix_nonneg hd ha l i)
  have h' : 0 < v := by linarith
  apply hb.2 l
  funext i
  have hk := mul_nonneg hu (mix_nonneg hd ha l i)
  change mix D b l i = 0
  exact le_antisymm (by by_contra! ht; linarith only [hz i,hk,mul_pos h' ht])
    (mix_nonneg hd hb l i)

def whole (D : Left n r) (hd : ∀ i k, 0 ≤ D i k) (a : good D j) : source n j r :=
  ⟨(mix D a.val,0),⟨D,a.val,hd,a.property.1,fun _ _ => rfl⟩,
    (empty_factors (fun _ _ => rfl)).pad (Nat.zero_le _),
    fun l => Or.inl ⟨a.property.2 l,rfl⟩⟩

theorem whole_cont (D : Left n r) (hd : ∀ i k, 0 ≤ D i k) (j : ℕ) :
    Continuous (whole (j:=j) D hd) := by
  refine Continuous.subtype_mk ((continuous_pi fun l => continuous_pi fun i => ?_).prodMk
    continuous_const) _
  exact continuous_finsetSum _ fun k _ => continuous_const.mul
    ((continuous_apply l).comp ((continuous_apply k).comp continuous_subtypeVal))

theorem one_connected (hn : 3 ≤ n) (hf : Factors (slack n) r) (j : ℕ) :
    ∃ S : Set (source n j r), IsConnected S ∧ tests (slack n) j ⊆ emit n j r '' S := by
  obtain ⟨D,a,hd,ha,he⟩ := hf
  let coeff (π : Equiv.Perm (Slot n j)) : Right n j r := fun k l => a k (π l).2
  have eqn (π : Equiv.Perm (Slot n j)) : mix D (coeff π) = batch (slack n) π :=
    funext fun l => funext fun i => (he i (π l).2).symm
  have hg (π : Equiv.Perm (Slot n j)) : coeff π ∈ good D j := by
    refine ⟨fun k _ => ha k _,fun l => ?_⟩
    rw [eqn]
    exact nonzero hn _
  have hc : IsConnected (good D j) :=
    (convex_good hd j).isConnected ⟨_,hg (Equiv.refl _)⟩
  have : ConnectedSpace (good D j) := isConnected_iff_connectedSpace.mp hc
  refine ⟨range (whole D hd),isConnected_range (whole_cont D hd j),?_⟩
  rintro _ ⟨π,rfl⟩
  refine ⟨_,mem_range_self (f:=whole D hd) ⟨coeff π,hg π⟩,?_⟩
  change mix D (coeff π) + 0 = _
  rw [add_zero,eqn]

end RankCompetition.NR01.Shared
