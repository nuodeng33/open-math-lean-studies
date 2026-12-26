import SignSheet
open Set Filter Topology Polynomial SignBudget
namespace MF01.General
noncomputable section

abbrev FiniteScaleSource (m : ℕ) := {s : Fin (2*m) → ℝ // ∀ i, s i≠0}

def extendFiniteScale (m : ℕ) (s : FiniteScaleSource m) : ScaleSource m :=
  ⟨fun k => if h:k<2*m then s.val ⟨k,h⟩ else 1,
    fun k => by dsimp; split; exact s.property _; norm_num,
    fun k hk => by simp [not_lt.mpr hk]⟩

def finiteScaleEquiv (m : ℕ) : ScaleSource m ≃ FiniteScaleSource m where
  toFun s := ⟨fun i => s.val i,fun i => s.property.1 i.val⟩
  invFun := extendFiniteScale m
  left_inv s := by
    apply Subtype.ext
    funext k
    change (if h:k<2*m then s.val k else 1) = s.val k
    split
    · rfl
    · rename_i h
      exact (s.property.2 k (by omega)).symm
  right_inv s := by
    apply Subtype.ext
    funext k
    simp [extendFiniteScale,k.isLt]

def finiteScaleHomeo (m : ℕ) : ScaleSource m ≃ₜ FiniteScaleSource m where
  toEquiv := finiteScaleEquiv m
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    change Continuous (fun s : ScaleSource m => s.val i.val)
    exact (continuous_apply i.val).comp continuous_subtypeVal
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro k
    change Continuous (fun s : FiniteScaleSource m => if h:k<2*m then s.val ⟨k,h⟩ else 1)
    split
    · exact (continuous_apply _).comp continuous_subtypeVal
    · exact continuous_const

abbrev ChartAmbient (m : ℕ) := (FreeIndex m → ℝ) × (Fin (2*m) → ℝ)

def chartDomain (m : ℕ) : Set (ChartAmbient m) :=
    {x : FreeIndex m → ℝ | x (freeReadoutIndex m) ≠ 0} ×ˢ {s : Fin (2*m) → ℝ | ∀ i, s i≠0}

def rawFiniteHomeo (m : ℕ) :
    {z : RawWeights m // z∈fullDegree m} ≃ₜ
    (FreeSource m × FiniteScaleSource m) :=
  (fullDegreeFreeHomeo m).trans ((Homeomorph.refl _).prodCongr (finiteScaleHomeo m))

def rawChartHomeo (m : ℕ) : {z : RawWeights m // z∈fullDegree m} ≃ₜ chartDomain m :=
  (rawFiniteHomeo m).trans ((Homeomorph.Set.prod ({x : FreeIndex m → ℝ | x (freeReadoutIndex m) ≠ 0}) ({s : Fin (2*m) → ℝ | ∀ i, s i≠0})).symm)

theorem chartDomain_open (m : ℕ) : IsOpen (chartDomain m) := by
  have ho : IsOpen {x : FreeIndex m → ℝ | x (freeReadoutIndex m) ≠ 0} :=
    isOpen_ne.preimage (continuous_apply _)
  have hs : IsOpen {x : Fin (2*m) → ℝ | ∀ i, x i ≠ 0} := by
    convert (isOpen_iInter_of_finite fun i : Fin (2*m) => isOpen_ne.preimage
      (continuous_apply i) : IsOpen (⋂ i : Fin (2*m), {x : Fin (2*m) → ℝ | x i ≠ 0})) using 1
    ext x
    simp
  exact ho.prod hs

def fillFree (m : ℕ) (x : FreeIndex m → ℝ) : RawWeights m :=
  fun k => if h : isPivot m k then 1 else x ⟨k,h⟩

lemma fillFree_eq (m : ℕ) (z : FreeSource m) : fillFree m z.val = freeToRaw m z := rfl

lemma continuous_fillFree (m : ℕ) : Continuous (fillFree m) := by
  apply continuous_pi
  intro k
  unfold fillFree
  split
  · exact continuous_const
  · exact continuous_apply _

lemma fillFree_combo (m : ℕ) (x y : FreeIndex m → ℝ) (a b : ℝ) (h : a+b=1) :
    fillFree m (a • x + b • y) = a • fillFree m x+b • fillFree m y := by
  funext k
  by_cases hk : isPivot m k
  · unfold fillFree
    rw [dite_eq_left hk]
    change 1 = a * (if h : isPivot m k then 1 else x ⟨k,h⟩) + b * (if h : isPivot m k then 1 else y ⟨k,h⟩)
    rw [dite_eq_left hk,dite_eq_left hk]
    simpa using h.symm
  · simp [fillFree,hk]

lemma slots_combo (m : ℕ) (x y : RawWeights m) (a b : ℝ) (j i : ℕ) :
    SignBudget.Pencil.Compiler.slots m (a • x+b • y) j i =
      a*SignBudget.Pencil.Compiler.slots m x j i+b*SignBudget.Pencil.Compiler.slots m y j i := by
  unfold SignBudget.Pencil.Compiler.slots
  split <;> simp

lemma eFree_combo (m : ℕ) (x y : FreeIndex m → ℝ) (a b : ℝ) (h : a+b=1) (j : ℕ) :
    eRaw m (fillFree m (a • x+b • y)) j =
      a*eRaw m (fillFree m x) j+b*eRaw m (fillFree m y) j := by
  rw [fillFree_combo m x y a b h]
  unfold eRaw
  rw [slots_combo,slots_combo]
  ring

def ambientSheet (m : ℕ) (lsign : Bool) (sg esg : ℕ → Bool) : Set (ChartAmbient m) :=
  {p | strictSign lsign (p.1 (freeReadoutIndex m)) ∧
    (∀ k : Fin (2*m), strictSign (sg k) (p.2 k)) ∧
    (∀ j : Fin m, 3≤j.val → strictSign (esg j) (eRaw m (fillFree m p.1) j))}

lemma strictSign_nonzero {b : Bool} {x : ℝ} (h : strictSign b x) : x≠0 := by
  cases b <;> simp [strictSign] at h <;> linarith

theorem ambientSheet_subset_domain (m : ℕ) (lsign : Bool) (sg esg : ℕ → Bool) :
    ambientSheet m lsign sg esg ⊆ chartDomain m := by
  intro p hp
  exact ⟨strictSign_nonzero hp.1,fun k => strictSign_nonzero (hp.2.1 k)⟩

lemma strictSign_open (b : Bool) : IsOpen {x : ℝ | strictSign b x} := by
  cases b
  · exact isOpen_Iio
  · exact isOpen_Ioi

lemma strictSign_convex (b : Bool) : Convex ℝ {x : ℝ | strictSign b x} := by
  cases b
  · exact convex_Iio _
  · exact convex_Ioi _

theorem ambientSheet_open (m : ℕ) (lsign : Bool) (sg esg : ℕ → Bool) :
    IsOpen (ambientSheet m lsign sg esg) := by
  have hlead : IsOpen {p : ChartAmbient m | strictSign lsign (p.1 (freeReadoutIndex m))} := by
    change IsOpen ((fun p : ChartAmbient m => p.1 (freeReadoutIndex m)) ⁻¹' {x | strictSign lsign x})
    exact (strictSign_open lsign).preimage ((continuous_apply _).comp continuous_fst)
  have hs : IsOpen (⋂ k : Fin (2*m), {p : ChartAmbient m | strictSign (sg k) (p.2 k)}) :=
    by
    apply isOpen_iInter_of_finite
    intro k
    change IsOpen ((fun p : ChartAmbient m => p.2 k) ⁻¹' {x | strictSign (sg k) x})
    exact (strictSign_open _).preimage ((continuous_apply k).comp continuous_snd)
  have he : IsOpen (⋂ j : Fin m, {p : ChartAmbient m | 3≤j.val → strictSign (esg j) (eRaw m (fillFree m p.1) j)}) := by
    apply isOpen_iInter_of_finite
    intro j
    by_cases hj : 3≤j.val
    · simp only [hj,true_implies]
      have hc : Continuous (fun p : RawWeights m => eRaw m p j) :=
        ((continuous_slots m _ _).sub (continuous_slots m _ _)).div_const 2
      change IsOpen ((fun p : ChartAmbient m => eRaw m (fillFree m p.1) j) ⁻¹' {x | strictSign (esg j) x})
      exact (strictSign_open _).preimage (hc.comp ((continuous_fillFree m).comp continuous_fst))
    · simp [hj]
  convert hlead.inter (hs.inter he) using 1
  ext p
  simp [ambientSheet]

theorem ambientSheet_convex (m : ℕ) (lsign : Bool) (sg esg : ℕ → Bool) :
    Convex ℝ (ambientSheet m lsign sg esg) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_,?_,?_⟩
  · exact (strictSign_convex lsign) hx.1 hy.1 ha hb hab
  · intro k
    exact (strictSign_convex (sg k)) (hx.2.1 k) (hy.2.1 k) ha hb hab
  · intro j hj
    change strictSign (esg j) (eRaw m (fillFree m (a • x.1+b • y.1)) j)
    rw [eFree_combo m _ _ a b hab]
    exact (strictSign_convex (esg j)) (hx.2.2 j hj) (hy.2.2 j hj) ha hb hab

end
end MF01.General
