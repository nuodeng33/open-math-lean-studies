module

public import RankCompetition.NR01.Model
public import StructureCompetition.FiniteCover

/-! An exact distance interpretation of Chapter 7 menus on columns.
Each strategy commits to one dictionary before the column is revealed.
A readout may be chosen after that observation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real
namespace RankCompetition.NR01
open StructureCompetition Set

variable {n m j r : ℕ}

abbrev Dict (n r : ℕ) := Fin n → Fin r → Icc (0 : ℝ) 1
abbrev Coef (r : ℕ) := Fin r → Icc (0 : ℝ) 2

def readout (D : Dict n r) (a : Coef r) (i : Fin n) : ℝ :=
  ∑ k, (D i k).val * (a k).val

def strategy (D : Dict n r) : Set (Fin n → ℝ) := range (readout D)

def columns (A : Fin n → Fin m → ℝ) : Fin m → Fin n → ℝ := fun l i => A i l

def outputs (n m r j : ℕ) : Set (Fin m → Fin n → ℝ) :=
  ⋃ σ : Fin m → Fin j, range
    (fun p : (Fin j → Dict n r) × (Fin m → Coef r) =>
      fun l => readout (p.1 (σ l)) (p.2 l))

def menuValue (A : Fin n → Fin m → ℝ) (r j : ℕ) :=
  W (strategy (n:=n) (r:=r)) (range (columns A)) j

theorem continuous_readout :
    Continuous (fun p : Dict n r × Coef r => readout p.1 p.2) := by
  unfold readout
  fun_prop

theorem compact_strategy (D : Dict n r) : IsCompact (strategy D) :=
  isCompact_range (continuous_readout.comp (continuous_const.prodMk continuous_id))

theorem strategy_ne (D : Dict n r) : (strategy D).Nonempty :=
  ⟨readout D (fun _ => ⟨0,by constructor <;> norm_num⟩),mem_range_self _⟩

theorem compact_outputs : IsCompact (outputs n m r j) := by
  apply isCompact_iUnion
  intro σ
  apply isCompact_range
  apply continuous_pi
  intro l
  unfold readout
  fun_prop

theorem outputs_mem {Y : Fin m → Fin n → ℝ} :
    Y ∈ outputs n m r j ↔
      ∃ (D : Fin j → Dict n r) (σ : Fin m → Fin j) (a : Fin m → Coef r),
        ∀ l, readout (D (σ l)) (a l) = Y l := by
  constructor
  · intro hy
    obtain ⟨σ,⟨D,a⟩,rfl⟩ := mem_iUnion.mp hy
    exact ⟨D,σ,a,fun _ => rfl⟩
  · rintro ⟨D,σ,a,ha⟩
    exact mem_iUnion.mpr ⟨σ,⟨D,a⟩,funext ha⟩

theorem outputs_ne (hj : 1 ≤ j) : (outputs n m r j).Nonempty := by
  have : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
  let D : Dict n r := fun _ _ => ⟨0,by constructor <;> norm_num⟩
  let a : Coef r := fun _ => ⟨0,by constructor <;> norm_num⟩
  exact ⟨fun _ => readout D a, outputs_mem.mpr
    ⟨fun _ => D,fun _ => ⟨0,hj⟩,fun _ => a,fun _ => rfl⟩⟩

/-- Equality for the entire error curve, including strictly positive tolerances.
The infimum on the right is attained by compactness. -/
theorem menuValue_eq [NeZero m] (A : Fin n → Fin m → ℝ) (r : ℕ) (hj : 1 ≤ j) :
    menuValue A r j = Metric.infDist (columns A) (outputs n m r j) := by
  classical
  let S := strategy (n:=n) (r:=r)
  let K := range (columns A)
  have hk : IsCompact K := (finite_range _).isCompact
  have hn : K.Nonempty := range_nonempty _
  have hi : Nonempty (Dict n r) := ⟨fun _ _ => ⟨0,by constructor <;> norm_num⟩⟩
  have hfi : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
  change W S K j = _
  apply le_antisymm
  · obtain ⟨Y,hY,he⟩ := compact_outputs.exists_infDist_eq_dist (outputs_ne hj) (columns A)
    rw [he]
    obtain ⟨D,σ,a,ha⟩ := outputs_mem.mp hY
    let T := Finset.univ.image D
    have ht : T.Nonempty := Finset.univ_nonempty.image _
    have hc : T.card ≤ j := Finset.card_image_le.trans (by simp)
    refine (W_le_menuErr S hk hn T ht hc).trans ((menuErr_le_iff S hn T ht _ hk).mpr ?_)
    rintro _ ⟨l,rfl⟩
    have hd : D (σ l) ∈ T := Finset.mem_image_of_mem D (Finset.mem_univ _)
    refine (Finset.inf'_le (f:=fun d => strategyErr S d (columns A l)) hd).trans ?_
    rw [strategyErr_eq_infDist_S]
    exact (Metric.infDist_le_dist_of_mem (show Y l ∈ S (D (σ l)) from ⟨a l,ha l⟩)).trans
      ((dist_pi_le_iff dist_nonneg).mp le_rfl l)
  · refine le_csInf (W_set_nonempty S K hj) ?_
    rintro z ⟨T,ht,hc,rfl⟩
    have htne : Nonempty ↥T := ht.to_subtype
    have hcard : Fintype.card ↥T ≤ j := by simpa using hc
    let e := (Fintype.equivFin ↥T).toEmbedding.trans (Fin.castLEEmb hcard)
    let D : Fin j → Dict n r := fun i => (Function.invFun e i).val
    have he (x : ↥T) : D (e x) = x.val :=
      congrArg Subtype.val (Function.leftInverse_invFun e.injective x)
    have hbound := (menuErr_le_iff S hn T ht _ hk).mp (le_refl (menuErr S K T ht))
    have aux (l : Fin m) : ∃ (k : Fin j) (v : Coef r),
        dist (columns A l) (readout (D k) v) ≤ menuErr S K T ht := by
      obtain ⟨d,hd,hd'⟩ := Finset.exists_mem_eq_inf' ht (fun d => strategyErr S d (columns A l))
      obtain ⟨y,⟨v,rfl⟩,hv⟩ := (compact_strategy d).exists_infDist_eq_dist
        (strategy_ne d) (columns A l)
      refine ⟨e ⟨d,hd⟩, v, ?_⟩
      rw [he]
      change dist (columns A l) (readout d v) ≤ _
      rw [←hv,←strategyErr_eq_infDist_S,←hd']
      exact hbound _ (mem_range_self l)
    choose σ a ha using aux
    have hnonneg := (menuPointErr_nonneg S T ht (columns A 0)).trans
      (hbound _ (mem_range_self _))
    exact (Metric.infDist_le_dist_of_mem (outputs_mem.mpr
      ⟨D,σ,a,fun _ => rfl⟩)).trans ((dist_pi_le_iff hnonneg).mpr ha)

theorem menuValue_zero_iff [NeZero m] (A : Fin n → Fin m → ℝ) (r : ℕ) (hj : 1 ≤ j) :
    menuValue A r j = 0 ↔ columns A ∈ outputs n m r j := by
  rw [menuValue_eq A r hj, compact_outputs.isClosed.mem_iff_infDist_zero (outputs_ne hj)]

end RankCompetition.NR01
