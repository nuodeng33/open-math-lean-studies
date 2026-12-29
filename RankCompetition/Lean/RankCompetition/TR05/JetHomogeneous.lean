module

public import RankCompetition.TR05.JetGrid
public import RankCompetition.TR05.JetUnits

/-!
Transfer a rank witness with all factor entries free to the normalized chart. This includes paths which vanish at the chosen pivot.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}
    {I : Type} {b : I → ℕ}

def lookupGrid (hb : ∀ i, 0 < b i) (f : Arrays b (Digit n S)) (i : I)
    (v : Local (b i)) (q : Cell n S) :=
  lastCoeff (b i) (hb i) (v * ∏ j ∈ raw n S q, f i j)

def stripe (hb : ∀ i, 0 < b i) (f : Arrays b (Digit n S)) (i : I)
    (v : Local (b i)) (l : S) (a : Fin (n l)) (q : Cell n S) :=
  if q l = a then lookupGrid hb f i v q else 0

variable (p : Full n) (hb : ∀ i, 0 < b i) (f g : Arrays b (Digit n S))
    (he : ∀ i k, g i k * f i k = 1)

def affinePaths : Arrays b (Option (Coord p S)) :=
  fun i => gauge p (f i) (g i)

include he in
theorem radial_in (i : I) (v : Local (b i)) :
    lookupGrid hb f i v ∈ columns (radialMask (chart p S)) hb (affinePaths p f g) := by
  let H := radialMask (chart p S)
  let y := affinePaths p f g
  convert col_mem H hb y i none (v * y i none) using 1
  funext q
  rw [scaled,ite_eq_left (show none ∈ H q from none_mem_insertNone)]
  dsimp only [lookupGrid,H,y,affinePaths]
  rw [gauge_grid p q _ _ (he i)]

include he in
theorem stripe_off (i : I) (v : Local (b i)) (l : S) (a : Fin (n l)) (ha : a ≠ p l) :
    stripe hb f i v l a ∈ columns (radialMask (chart p S)) hb (affinePaths p f g) := by
  let H := radialMask (chart p S)
  let y := affinePaths p f g
  let k : Option (Coord p S) := some ⟨l,⟨a,ha⟩⟩
  convert col_mem H hb y i k (v * y i k) using 1
  funext q
  rw [scaled]
  have hk : k ∈ H q ↔ q l = a := some_mem_insertNone.trans (mem_mask ..)
  simp only [stripe,hk,lookupGrid,y,affinePaths,H,gauge_grid p q _ _ (he i)]

include he in
theorem stripe_in (i : I) (v : Local (b i)) (l : S) (a : Fin (n l)) :
    stripe hb f i v l a ∈ columns (radialMask (chart p S)) hb (affinePaths p f g) := by
  by_cases ha : a = p l
  · have hh : ∑ z, stripe hb f i v l z = lookupGrid hb f i v := by
      funext q
      rw [Finset.sum_apply]
      simp [stripe]
    rw [← add_sum_erase _ _ (mem_univ a)] at hh
    rw [eq_sub_of_add_eq hh]
    refine Submodule.sub_mem _ (radial_in p hb f g he i v) (Submodule.sum_mem _ ?_)
    exact fun z hz => stripe_off p hb f g he i v l z
      (fun h => (mem_erase.mp hz).1 (h.trans ha.symm))
  exact stripe_off p hb f g he i v l a ha

include he in
theorem raw_le :
    columns (raw n S) hb f ≤ columns (radialMask (chart p S)) hb (affinePaths p f g) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,⟨l,a⟩,v,rfl⟩
  have h : col (raw n S) hb f i ⟨l,a⟩ v = stripe hb f i (v * g i ⟨l,a⟩) l a := by
    have hh := scaled (raw n S) hb f i ⟨l,a⟩ (v * g i ⟨l,a⟩)
    rw [mul_assoc,he,mul_one] at hh
    funext q
    simp only [hh,stripe,lookupGrid,mem_raw]
  rw [h]
  exact stripe_in p hb f g he i _ l a

theorem lifted [Fintype I] {rank : ℕ} (h : rank ≤ finrank ℝ (columns (raw n S) hb f)) :
    Attains (radialMask (chart p S)) b rank := by
  obtain ⟨x,y,hxy,hm⟩ := with_inverses (raw n S) hb f
  exact free_columns _ hb (affinePaths p x y)
    ((h.trans hm).trans (Submodule.finrank_mono (raw_le p hb x y hxy)))

end RankCompetition.TR05.Jet
