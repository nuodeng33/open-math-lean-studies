module

public import GroupDecayPalomarNumerals

public import MAISDecayOrbit

@[expose] public section

/-! Shape (3,2): a tabloid is its bottom-row 2-set. Row-incidence
intertwines the tabloid representation and the point permutation module.
Compute its section over ℂ and a nonzero alternating column vector. -/
namespace MAIS.CosetSelection
noncomputable section
open MAIS.Decay

abbrev Tab := TwoSet → ℂ
abbrev Pts := Fin 5 → ℂ

def incidence : Tab →ₗ[ℂ] Pts where
  toFun w i := ∑ p : TwoSet, if i ∈ p.val then w p else 0
  map_add' x y := by ext i; simp [ite_add_zero,Finset.sum_add_distrib]
  map_smul' c x := by ext i; simp [Finset.mul_sum,mul_ite]

def liftPoints : Pts →ₗ[ℂ] Tab where
  toFun v p := ((∑ i ∈ p.val, v i) - (∑ i, v i)/4)/3
  map_add' x y := by ext p; simp [Finset.sum_add_distrib]; ring
  map_smul' c x := by ext p; simp [← Finset.mul_sum]; ring

set_option maxRecDepth 14000 in
theorem incidence_counts :
    ∀ i j : Fin 5, (∑ p : TwoSet, if i ∈ p.val ∧ j ∈ p.val then 1 else 0 : ℕ) =
      if i=j then 4 else 1 := by decide

theorem retract_points (v : Pts) : incidence (liftPoints v) = v := by
  suffices incidence ∘ₗ liftPoints = LinearMap.id by exact DFunLike.congr_fun this v
  apply (Pi.basisFun ℂ (Fin 5)).ext
  intro j
  rw [Pi.basisFun_apply,LinearMap.comp_apply,LinearMap.id_apply]
  ext i
  have hc (k : Fin 5) :
      (∑ p : TwoSet, if i ∈ p.val ∧ k ∈ p.val then 1 else 0 : ℂ) =
      if i=k then 4 else 1 := by
    simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,Nat.cast_ofNat] using
      congrArg (Nat.cast : ℕ → ℂ) (incidence_counts i k)
  have hu := hc i
  simp only [and_self,if_true] at hu
  calc
    _ = ((∑ p : TwoSet, if i ∈ p.val ∧ j ∈ p.val then 1 else 0 : ℂ) -
        (∑ p : TwoSet, if i ∈ p.val then 1 else 0 : ℂ)/4)/3 := by
          rw [Finset.sum_div,← Finset.sum_sub_distrib,Finset.sum_div]
          change (∑ p : TwoSet, if i ∈ p.val then liftPoints (Pi.single j (1:ℂ)) p else 0) = _
          apply Finset.sum_congr rfl
          intro p _
          by_cases hi : i ∈ p.val <;> by_cases hj : j ∈ p.val <;>
            simp [liftPoints,Pi.single_apply,hi,hj]
    _ = _ := by rw [hc,hu]; by_cases h : i=j <;> norm_num [Pi.single_apply,h]

theorem incidence_equivariant (g : S5) (w : Tab) :
    incidence (onFunctions TwoSet g w) = onFunctions (Fin 5) g (incidence w) := by
  ext i
  change (∑ p : TwoSet, if i ∈ p.val then w (g⁻¹ • p) else 0) =
    ∑ p : TwoSet, if g⁻¹ i ∈ p.val then w p else 0
  apply Fintype.sum_equiv (MulAction.toPerm g⁻¹)
  intro p
  change _ = if g⁻¹ i ∈ p.val.map (g⁻¹).toEmbedding then w (g⁻¹ • p) else 0
  simp
  rw [show (Equiv.symm g⁻¹) ((Equiv.symm g) i) = i from g.apply_symm_apply i]

section
local instance finFivePalomarInstance : NeZero (4 + 1 : ℕ) := groupPalomarFinFive
theorem bdCardPalomar : ({1,3} : Finset (Fin 5)).card = 2 := by decide
def bd : TwoSet := ⟨{1,3},bdCardPalomar⟩
theorem adCardPalomar : ({0,3} : Finset (Fin 5)).card = 2 := by decide
def ad : TwoSet := ⟨{0,3},adCardPalomar⟩
theorem bcCardPalomar : ({1,2} : Finset (Fin 5)).card = 2 := by decide
def bc : TwoSet := ⟨{1,2},bcCardPalomar⟩
theorem acCardPalomar : ({0,2} : Finset (Fin 5)).card = 2 := by decide
def ac : TwoSet := ⟨{0,2},acCardPalomar⟩
end
def tab (p : TwoSet) : Tab := Pi.single p 1
/-- Alternating both two-box columns (0,1),(2,3); singleton column 4. -/
def alternating32 : Tab := tab bd - tab ad - tab bc + tab ac

theorem alternating_nonzero : alternating32 ≠ 0 := by
  intro h
  have hc := congrFun h bd
  simp [alternating32,tab,show bd ≠ ad by decide,
    show bd ≠ bc by decide,show bd ≠ ac by decide] at hc

theorem incidence_tab (p : TwoSet) (i : Fin 5) :
    incidence (tab p) i = if i ∈ p.val then 1 else 0 := by
  change (∑ q : TwoSet, if i ∈ q.val then Pi.single p (1:ℂ) q else 0) = _
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hq; simp [hq]
  · simp

theorem alternating_kernel : incidence alternating32 = 0 := by
  simp only [alternating32,map_add,map_sub]
  ext i
  simp only [Pi.add_apply,Pi.sub_apply,incidence_tab,Pi.zero_apply]
  fin_cases i <;> norm_num [bd,ad,bc,ac,show (0:Fin 5) ≠ 3 by decide,
    show (0:Fin 5) ≠ 2 by decide,show (1:Fin 5) ≠ 2 by decide,show (1:Fin 5) ≠ 3 by decide]

#print axioms retract_points
#print axioms incidence_equivariant
#print axioms alternating_kernel
end
end MAIS.CosetSelection
