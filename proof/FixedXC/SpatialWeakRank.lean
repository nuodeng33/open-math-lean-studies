module

public import FixedXC.SpatialWeakSign

/-! A rank drop on a list of endpoints with supporting minor signs.
The rank bounds also hold when the column set is infinite. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Spatial

open Module PolygonXC

variable {n d r : ℕ} {J : Type} {P : Fin n → Row (d+1)} {l u : Fin n}

/-- The column space is contained in the image of evaluating the dual space. -/
theorem rank_of_forms {E : Type} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]
    (v : Fin n → E) (F : J → E →ₗ[ℝ] ℝ) :
    (Matrix.of (fun i j => F j (v i))).rank ≤ finrank ℝ E := by
  let M := Matrix.of (fun i j => F j (v i))
  let e : Module.Dual ℝ E →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun f i => f (v i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : Submodule.span ℝ (Set.range M.col) ≤ LinearMap.range e := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨F j,rfl⟩
  rw [← Matrix.finrank_span_range_col]
  exact (Submodule.finrank_mono h).trans
    ((LinearMap.finrank_range_le e).trans (Subspace.dual_finrank_eq.le))

theorem rank_of_proper_span (ht : Submodule.span ℝ (Set.range P) ≠ ⊤)
    (F : J → TestForm (d+1)) :
    (Matrix.of (fun i j => F j (P i))).rank ≤ d := by
  let S := Submodule.span ℝ (Set.range P)
  let v (i) : S := ⟨P i,Submodule.subset_span (Set.mem_range_self i)⟩
  have hd : finrank ℝ S ≤ d := by
    have h := Submodule.finrank_lt ht
    rw [show finrank ℝ (Row (d+1)) = d+1 by simp [Row]] at h
    exact Nat.le_of_lt_succ h
  exact (rank_of_forms v (fun j => (F j).comp S.subtype)).trans hd

theorem rank_of_vanish {x : Row (d+1)} (hx : x ≠ 0) (v : Fin n → Row (d+1))
    (F : J → TestForm (d+1)) (hz : ∀ j, F j x = 0) :
    (Matrix.of (fun i j => F j (v i))).rank ≤ d := by
  let K := Submodule.span ℝ ({x} : Set (Row (d+1)))
  have hk (j) : K ≤ LinearMap.ker (F j) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr (hz j))
  have hp : finrank ℝ K = 1 := finrank_span_singleton hx
  have h := K.finrank_quotient_add_finrank
  rw [hp,show finrank ℝ (Row (d+1)) = d+1 by simp [Row]] at h
  have hd : finrank ℝ (Row (d+1) ⧸ K) ≤ d := by omega
  exact (rank_of_forms (K.mkQ ∘ v) (fun j => K.liftQ (F j) (hk j))).trans hd

/-- Reinsert one all-zero row for free. -/
theorem width_restore {M : Fin n → J → ℝ} {e : Fin (n-1) ↪ Fin n}
    (h : Width (M ∘ e) r) (hz : ∀ i, i ∉ Set.range e → ∀ j, M i j = 0) :
    Width M r := by
  classical
  obtain ⟨U,hu,hv⟩ := h
  let V i := if hi : i ∈ Set.range e then U (Classical.choose hi) else 0
  refine ⟨V,fun i k => ?_,fun j => ?_⟩
  · unfold V
    split
    · exact hu _ _
    · exact le_rfl
  obtain ⟨c,hc,he⟩ := hv j
  refine ⟨c,hc,fun i => ?_⟩
  unfold V
  split
  · next hi =>
      have h := he (Classical.choose hi)
      rw [Function.comp_apply,Classical.choose_spec hi] at h
      exact h
  · next hi => simp [hz _ hi j]

/-- A uniform width bound, allowing arbitrary sets of columns. -/
def RankCost (d n : ℕ) (b : ℝ) : Prop :=
  ∀ (J : Type) (M : Matrix (Fin n) J ℝ), (∀ i j, 0 ≤ M i j) → M.rank ≤ d →
    ∃ r : ℕ, (r : ℝ) ≤ b ∧ Width M r

variable {b : ℝ}

theorem vanish_width (hcost : RankCost d (n-1) b)
    (v : Fin n → Row (d+1)) (x : Fin n) (hx : v x ≠ 0) (F : J → TestForm (d+1))
    (hz : ∀ j, F j (v x) = 0) (hp : ∀ i j, 0 ≤ F j (v i)) :
    ∃ r : ℕ, (r : ℝ) ≤ b ∧ Width (fun i j => F j (v i)) r := by
  let T := Finset.univ.erase x
  have ht : T.card = n-1 := by simp [T]
  let e := (T.orderEmbOfFin ht).toEmbedding
  obtain ⟨r,hr,hw⟩ := hcost J _ (fun i j => hp (e i) j) (rank_of_vanish hx (v ∘ e) F hz)
  refine ⟨r,hr,width_restore (e := e) hw ?_⟩
  intro i hi j
  have hix : i = x := by
    by_contra h
    apply hi
    change i ∈ Set.range (T.orderEmbOfFin ht)
    rw [T.range_orderEmbOfFin ht]
    exact Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩
  exact hix.symm ▸ hz j

/-- One rank lower, twice, after removing an endpoint row from each
summand. Degenerate lists use a single lower-rank bound on all rows. -/
theorem EndSigns.width (hs : EndSigns P l u) (hl : l.val = 0) (hu : u.val + 1 = n)
    (hlo : P l ≠ 0) (hup : P u ≠ 0)
    (hcost : RankCost d (n-1) b) (hflat : RankCost d n (2*b))
    (F : J → TestForm (d+1)) (hpos : ∀ i j, 0 ≤ F j (P i)) :
    ∃ r : ℕ, (r : ℝ) ≤ 2*b ∧ Width (fun i j => F j (P i)) r := by
  by_cases ht : Submodule.span ℝ (Set.range P) = ⊤
  · choose G H hg hh hgn hhn he using fun j =>
      hs.split hl hu ht (F j) (fun i => hpos i j)
    obtain ⟨a,ha,hA⟩ := vanish_width hcost P l hlo G hg (fun i j => hgn j i)
    obtain ⟨c,hc,hC⟩ := vanish_width hcost P u hup H hh (fun i j => hhn j i)
    refine ⟨a+c,by push_cast; linarith,?_⟩
    have sumEq : (fun i j => F j (P i)) = (fun i j => G j (P i) + H j (P i)) := by
      funext i j
      rw [he]
      rfl
    rw [sumEq]
    exact width_add hA hC
  · exact hflat J _ hpos (rank_of_proper_span ht F)

end FixedXC.Spatial
