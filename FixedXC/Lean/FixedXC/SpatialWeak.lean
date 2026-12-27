module

public import FixedXC.SpatialWeakRank

/-! The square-root bound under endpoint signs in dimension three.
Increasing maximal minors may vanish, and their common orientation
is only needed as one way of verifying the endpoint hypothesis. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Spatial

open PolygonXC

variable {n d m : ℕ} {l u : Fin n} {J : Type}

/-- Evaluate the original affine tests by homogeneous linear forms. -/
theorem test_forms (p : Fin n → Point d) :
    ∃ F : Test p → TestForm (d+1), ∀ i j, testColumn p i j = F j (homogenize p i) := by
  let B := EuclideanSpace.basisFun (Fin d) ℝ
  let c (j : Test p) : Row (d+1) := Fin.cons j.val.2 (fun k => j.val.1 (B k))
  let F (j : Test p) : TestForm (d+1) :=
    { toFun := fun z => z ⬝ᵥ c j
      map_add' := fun _ _ => add_dotProduct _ _ _
      map_smul' := fun _ _ => smul_dotProduct _ _ _ }
  refine ⟨F,fun i j => ?_⟩
  have h : j.val.1 (p i) = ∑ k, p i k * j.val.1 (B k) := by
    have he := congrArg j.val.1 (B.sum_repr (p i)).symm
    simpa only [map_sum,map_smul,smul_eq_mul,B,EuclideanSpace.basisFun_repr] using he
  change testColumn p i j = ∑ k, homogenize p i k * c j k
  rw [Fin.sum_univ_succ]
  simp only [testColumn,homogenize,c,h,Fin.cons_zero,Fin.cons_succ,one_mul,add_comm]

theorem homogenize_ne (p : Fin n → Point d) (i : Fin n) : homogenize p i ≠ 0 := by
  intro h
  have he : (1 : ℝ) = 0 := congrFun h 0
  exact one_ne_zero he

/-- The cost lemma in arbitrary dimension. -/
theorem EndSigns.extension {p : Fin n → Point d} (hs : EndSigns (homogenize p) l u)
    (hl : l.val = 0) (hu : u.val + 1 = n) {b : ℝ}
    (hcost : RankCost d (n-1) b) (hflat : RankCost d n (2*b)) :
    ∃ r : ℕ, (r : ℝ) ≤ 2*b ∧ HasExtendedFormulation (convexHull ℝ (Set.range p)) r := by
  obtain ⟨F,hF⟩ := test_forms p
  obtain ⟨r,hr,hw⟩ := hs.width hl hu (homogenize_ne _ _) (homogenize_ne _ _)
    hcost hflat F (fun i j => (j.property i).trans_eq (hF i j))
  have eq : testColumn p = fun i j => F j (homogenize p i) := funext fun i => funext (hF i)
  rw [← eq] at hw
  exact ⟨r,hr,formulation_of_test_width (by omega) p hw⟩

private theorem planar_cost (hn : 2 ≤ n) :
    RankCost 3 (n-1) (168 * Real.sqrt ↑(n-1) + 5) ∧
    RankCost 3 n (2 * (168 * Real.sqrt ↑(n-1) + 5)) := by
  refine ⟨fun _ M h hM => width_of_rank (by omega) M h hM,fun _ M h hM => ?_⟩
  obtain ⟨r,hr,hw⟩ := width_of_rank (by omega) M h hM
  have cmp : Real.sqrt n ≤ 2 * Real.sqrt ↑(n-1) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    norm_num
    exact_mod_cast (by omega : n ≤ 4*(n-1))
  exact ⟨r, by linarith,hw⟩

theorem EndSigns.spatial_width {P : Fin n → Row 4}
    (hs : EndSigns P l u) (hl : l.val = 0) (hu : u.val + 1 = n)
    (hlo : P l ≠ 0) (hup : P u ≠ 0)
    (F : J → Form) (hpos : ∀ i j, 0 ≤ F j (P i)) :
    ∃ r : ℕ, (r : ℝ) ≤ 336 * Real.sqrt ↑(n-1) + 10 ∧ Width (fun i j => F j (P i)) r := by
  by_cases hn : 2 ≤ n
  · obtain ⟨hcost,hflat⟩ := planar_cost hn
    obtain ⟨r,hr,hw⟩ := hs.width hl hu hlo hup hcost hflat F hpos
    exact ⟨r,by linarith,hw⟩
  have he : n = 1 := by omega
  refine ⟨n,by simp [he],fun i k => if i = k then 1 else 0,?_,fun j => ?_⟩
  · intro i k
    by_cases h : i = k <;> simp [h]
  exact ⟨_,fun i => hpos i j,fun i => by simp [ite_mul]⟩

theorem WeakOrder.restrict {P : Fin n → Row (d+1)} (h : WeakOrder P) (e : Fin m ↪o Fin n) :
    WeakOrder (P ∘ e) := by
  rcases h with h | h
  · exact Or.inl (fun a => h (a.trans e))
  · exact Or.inr (fun a => h (a.trans e))

/-- The matrix version also permits actual zero rows, including the
first or last row. -/
theorem WeakOrder.spatial_width {P : Fin n → Row 4} (h : WeakOrder P)
    (F : J → Form) (hp : ∀ i j, 0 ≤ F j (P i)) :
    ∃ r : ℕ, (r : ℝ) ≤ 336 * Real.sqrt ↑(n-1) + 10 ∧ Width (fun i j => F j (P i)) r := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 0 < n
    · by_cases hz : ∃ x, P x = 0
      · obtain ⟨x,hx⟩ := hz
        let T := Finset.univ.erase x
        have ht : T.card = n-1 := by simp [T]
        let e := T.orderEmbOfFin ht
        obtain ⟨r,hr,hw⟩ := ih (n-1) (by omega) (h.restrict e) (fun i j => hp (e i) j)
        have cmp : Real.sqrt ↑(n-1-1) ≤ Real.sqrt ↑(n-1) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le (n-1) 1)
        refine ⟨r,by linarith,width_restore (e := e.toEmbedding) hw ?_⟩
        intro i hi j
        have he : i = x := by
          by_contra hne
          apply hi
          change i ∈ Set.range (T.orderEmbOfFin ht)
          rw [T.range_orderEmbOfFin ht]
          exact Finset.mem_erase.mpr ⟨hne,Finset.mem_univ _⟩
        simp [he,hx]
      push Not at hz
      let a : Fin n := ⟨0,hn⟩
      let b : Fin n := ⟨n-1,by omega⟩
      have hb : b.val + 1 = n := by change n-1+1 = n; omega
      exact (h.endSigns (by decide : Odd 3) a b).spatial_width rfl hb (hz _) (hz _) F hp
    · exact ⟨0,by rw [Nat.cast_zero]; positivity,fun _ _ => 0,fun _ _ => le_rfl,
        fun j => ⟨0,fun _ => le_rfl,fun i => (hn ((Nat.zero_le i.val).trans_lt i.isLt)).elim⟩⟩

theorem weak_matrix {P : Fin n → Row 4} (h : WeakOrder P) (M : Matrix (Fin n) J ℝ)
    (hnn : ∀ i j, 0 ≤ M i j) (hM : ∀ j, ∃ c : Row 4, ∀ i, M i j = eval (P i) c) :
    ∃ r : ℕ, (r : ℝ) ≤ 336 * Real.sqrt ↑(n-1) + 10 ∧ Width M r := by
  choose c hc using hM
  have eq : (fun i j => dotForm (c j) (P i)) = M := funext fun i => funext fun j => (hc j i).symm
  obtain ⟨r,hr,hw⟩ := h.spatial_width (fun j => dotForm (c j)) (fun i j =>
    (hnn i j).trans_eq (congrFun (congrFun eq i) j).symm)
  rw [eq] at hw
  exact ⟨r,hr,hw⟩

theorem endpoint_extension {p : Fin n → Point 3}
    (h : EndSigns (homogenize p) l u) (hl : l.val = 0) (hu : u.val + 1 = n) :
    ∃ r : ℕ, (r : ℝ) ≤ 336 * Real.sqrt ↑(n-1) + 10 ∧
      HasExtendedFormulation (convexHull ℝ (Set.range p)) r := by
  obtain ⟨F,hF⟩ := test_forms p
  obtain ⟨r,hr,hw⟩ := h.spatial_width hl hu (homogenize_ne _ _) (homogenize_ne _ _)
    F (fun i j => (j.property i).trans_eq (hF i j))
  have eq : testColumn p = fun i j => F j (homogenize p i) := funext fun i => funext (hF i)
  rw [← eq] at hw
  exact ⟨r,hr,formulation_of_test_width (by omega) p hw⟩

/-- Exact bounded lift under a weak sign condition. Repeated points,
coplanar quadruples and lower-dimensional hulls are allowed. -/
theorem weak_extension (hn : 0 < n) (p : Fin n → Point 3) (h : WeakOrder (homogenize p)) :
    ∃ r : ℕ, (r : ℝ) ≤ 336 * Real.sqrt ↑(n-1) + 10 ∧
      HasExtendedFormulation (convexHull ℝ (Set.range p)) r :=
  endpoint_extension (h.endSigns (by decide : Odd 3) ⟨0,hn⟩ ⟨n-1,by omega⟩)
    rfl (by change n-1+1 = n; omega)

theorem weak_bound (hn : 0 < n) (p : Fin n → Point 3) (h : WeakOrder (homogenize p)) :
    (extensionComplexity (convexHull ℝ (Set.range p)) : ℝ) ≤ 336 * Real.sqrt ↑(n-1) + 10 := by
  obtain ⟨r,hr,hw⟩ := weak_extension hn p h
  exact (Nat.cast_le.mpr (extensionComplexity_le hw)).trans hr

end FixedXC.Spatial
