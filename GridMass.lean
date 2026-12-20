module
public import DyadicMass
@[expose] public section

/-! The finite product grid and rigorous lower Gaussian masses.
Only the witness locator and actual law are noncomputable. The list of cells,
their rational enclosures and their lower masses are executable. -/
open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
namespace MAIS.CoinLine.Cert
open Box Mixed

abbrev RowKey := ℤ × ℤ × ℤ × ℤ
abbrev Key (m : ℕ) := Fin m → RowKey
variable {m n : ℕ} {S : Net m} {p : Key m} {v : ℝ≥0} {V : Box}

def grid (m n : ℕ) : Finset (Key m) :=
  Fintype.piFinset fun _ => window n ×ˢ (window n ×ˢ (window n ×ˢ window n))

def enclosure (n : ℕ) (p : Key m) : State m :=
  fun j => (tile n (p j).1,tile n (p j).2.1,tile n (p j).2.2.1,tile n (p j).2.2.2)

def cell (n : ℕ) (p : Key m) : Set (Net m) :=
  Set.univ.pi fun j => piece n (p j).1 ×ˢ (piece n (p j).2.1 ×ˢ
    (piece n (p j).2.2.1 ×ˢ piece n (p j).2.2.2))

noncomputable def locate (n : ℕ) (S : Net m) : Key m :=
  fun j => (tag n (S j).1,tag n (S j).2.1,tag n (S j).2.2.1,tag n (S j).2.2.2)

theorem cell_m (n : ℕ) (p : Key m) : MeasurableSet (cell n p) := by
  apply (measurableSet_pi (Set.countable_univ : (Set.univ : Set (Fin m)).Countable)).mpr
  exact Or.inl fun _ _ => measurableSet_Ico.prod
    (measurableSet_Ico.prod (measurableSet_Ico.prod measurableSet_Ico))

theorem cell_iff : S ∈ cell n p ↔ locate n S = p := by
  simp only [cell,Set.mem_univ_pi,Set.mem_prod,piece_iff]
  constructor
  · intro h
    funext j
    exact Prod.ext (h j).1 (Prod.ext (h j).2.1 (Prod.ext (h j).2.2.1 (h j).2.2.2))
  · rintro rfl j
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem cell_holds (h : S ∈ cell n p) : HoldsNet (enclosure n p) S := by
  intro j
  have ht := Set.mem_univ_pi.mp h j
  exact ⟨piece_holds ht.1,piece_holds ht.2.1,piece_holds ht.2.2.1,piece_holds ht.2.2.2⟩

theorem enclosure_limit (S : Net m) :
    NarrowsNet (fun n => enclosure n (locate n S)) S :=
  fun _ => ⟨tile_limit _,tile_limit _,tile_limit _,tile_limit _⟩

theorem locate_eventual (S : Net m) : ∀ᶠ n in atTop, locate n S ∈ grid m n := by
  simp only [grid,Fintype.mem_piFinset,Finset.mem_product,locate]
  exact eventually_all.mpr fun j => (window_eventual _).and
    ((window_eventual _).and ((window_eventual _).and (window_eventual _)))

def lower (n : ℕ) (V : Box) (p : Key m) : ℚ :=
  ∏ j, tileLo n V (p j).1 * (tileLo n V (p j).2.1 *
    (tileLo n V (p j).2.2.1 * tileLo n V (p j).2.2.2))

theorem lower_real (n : ℕ) (V : Box) (p : Key m) :
    (lower n V p : ℝ) = ∏ j, (tileLo n V (p j).1 : ℝ) * ((tileLo n V (p j).2.1 : ℝ) *
    ((tileLo n V (p j).2.2.1 : ℝ) * (tileLo n V (p j).2.2.2 : ℝ))) := by
  unfold lower
  push_cast
  rfl

theorem mass_real (v : ℝ≥0) (n : ℕ) (p : Key m) :
    (initial m v).real (cell n p) =
      ∏ j, tileMass v n (p j).1 * (tileMass v n (p j).2.1 *
        (tileMass v n (p j).2.2.1 * tileMass v n (p j).2.2.2)) := by
  simp only [initial,cell,rowLaw,hiddenLaw,measureReal_def,Measure.pi_pi,Measure.prod_prod,
    ENNReal.toReal_prod,ENNReal.toReal_mul,tileMass]

theorem lower_nonneg (n : ℕ) (V : Box) (p : Key m) : 0 ≤ (lower n V p : ℝ) := by
  rw [lower_real]
  exact Finset.prod_nonneg fun j _ => mul_nonneg (tileLo_nonneg _ _ _)
    (mul_nonneg (tileLo_nonneg _ _ _) (mul_nonneg (tileLo_nonneg _ _ _) (tileLo_nonneg _ _ _)))

theorem lower_le (hv : 0 < (v:ℝ)) (hV : V.Holds v) (n : ℕ) (p : Key m) :
    (lower n V p : ℝ) ≤ (initial m v).real (cell n p) := by
  have H (k : ℤ) := (tile_bounds hv hV n k).1
  have H' (k : ℤ) := (tileLo_nonneg n V k).trans (H k)
  rw [lower_real,mass_real]
  refine Finset.prod_le_prod₀ (fun _ _ => ?_) (fun j _ => ?_)
  · exact mul_nonneg (tileLo_nonneg _ _ _) (mul_nonneg (tileLo_nonneg _ _ _)
      (mul_nonneg (tileLo_nonneg _ _ _) (tileLo_nonneg _ _ _)))
  · exact mul_le_mul (H _) (mul_le_mul (H _)
      (mul_le_mul (H _) (H _) (tileLo_nonneg _ _ _) (H' _))
      (mul_nonneg (tileLo_nonneg _ _ _) (tileLo_nonneg _ _ _)) (H' _))
      (mul_nonneg (tileLo_nonneg _ _ _) (mul_nonneg (tileLo_nonneg _ _ _) (tileLo_nonneg _ _ _)))
      (H' _)

theorem cell_ratio {V : ℕ → Box} (hv : 0 < (v:ℝ))
    (hV : ∀ n, (V n).Holds v) (hT : Narrows V v) (S : Net m) :
    Tendsto (fun n => (lower n (V n) (locate n S) : ℝ) /
      (initial m v).real (cell n (locate n S))) atTop (𝓝 1) := by
  let r := fun (x : ℝ) n => (tileLo n (V n) (tag n x) : ℝ) / tileMass v n (tag n x)
  have h (x : ℝ) : Tendsto (r x) atTop (𝓝 1) := tile_ratio hv hV hT x
  have hh (j : Fin m) := (h (S j).1).mul ((h (S j).2.1).mul
    ((h (S j).2.2.1).mul (h (S j).2.2.2)))
  have hprod := tendsto_finsetProd Finset.univ (fun j _ => hh j)
  simpa only [lower_real,mass_real,locate,Pi.mul_apply,r,div_mul_div_comm,
    Finset.prod_div_distrib,one_mul,Finset.prod_const_one] using hprod

#print axioms lower_le
#print axioms cell_ratio
end MAIS.CoinLine.Cert
