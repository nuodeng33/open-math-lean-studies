module

public import RA18.SparseDecodeGram
public import RA18.ComplementRank
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A deterministic convex decoding of the prices of a minimum obstruction. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Decoder
open Matrix Finset Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {S : Finset ι} {U : Matrix ι (Fin r) ℝ}
    {f c : ι → ℝ}


/-- Recover the unique maximizer of total price over the given closed
constraints. If there is no such maximizer the returned vector is zero. -/
def price (U : Matrix ι (Fin r) ℝ) (T : Finset (Finset ι)) : ι → ℝ :=
  if h : ∃ v, Best U T v then h.choose else 0

theorem best_unique {T : Finset (Finset ι)} {v : ι → ℝ}
    (hw : Best U T w) (hv : Best U T v) : v = w := by
  rcases le_total (∑ i, w i) (∑ i, v i) with h|h
  · exact hw.2 v hv.1 h
  exact (hv.2 w hw.1 h).symm

theorem decoded {T : Finset (Finset ι)} (hw : Best U T w) : price U T = w := by
  have h : ∃ v, Best U T v := ⟨w,hw⟩
  rw [price,dite_eq_left h]
  exact best_unique hw h.choose_spec

variable {n : ℕ}

theorem describe (V : Frame n r) (hv : Vᵀ * V = 1)
    (T : Finset (Finset (Fin n))) (v : Fin n → ℝ) :
    Best V T v ↔
    (∀ S ∈ T, principal V S v) ∧
    (∀ d, (∀ S ∈ T, principal V S d) → (∑ i, v i) ≤ ∑ i, d i → d = v) := by
  simp only [Best,Feasible,allows_principal hv]

theorem full_menu (hm : Minimum A w) (hr : 1 ≤ r) :
    ∃ T : Finset (Finset ι), T ⊆ tightSets A w ∧ T.card = Fintype.card ι ∧
      Best (scaled A w) T w := by
  obtain ⟨J,hJ,hc,hb⟩ := small_menu hm
  have hi : contacts A w ⊆ tightSets A w := by
    intro S h
    obtain ⟨_,he⟩ := (mem_filter.mp h).2
    exact mem_tight.mpr ⟨he.card,fun x => sub_nonneg.mp (he.psd x)⟩
  obtain ⟨T,hjt,ht,he⟩ := exists_subsuperset_card_eq hJ hc
    ((total_contacts hm hr).trans (card_le_card hi))
  refine ⟨T,ht,he,?_,fun v hv => hb.2 v (fun S h => hv S (hjt h))⟩
  intro S h
  obtain ⟨hs,hg⟩ := mem_tight.mp (ht h)
  exact allows hm.full hm.pos hs hg

theorem frame {B : Frame n r} {d : Fin n → ℝ}
    (hm : Minimum B d) (hr : 1 ≤ r) :
    ∃ (V : Frame n r) (T : Finset (Finset (Fin n))), Vᵀ * V = 1 ∧
      (∃ D : Frame r r, scaled B d = V * D) ∧
      T ⊆ tightSets B d ∧ T.card = n ∧ Best V T d ∧ price V T = d ∧ Boundary V d := by
  have hf := scaled_full hm.full hm.pos
  obtain ⟨T,hT,hc,hb⟩ := full_menu hm hr
  obtain ⟨V,hv,D,he,_⟩ := whiten (scaled B d) hf
  have hbe := best_basis he hf hb
  refine ⟨V,T,hv,⟨D,he⟩,hT,by simpa using hc,hbe,decoded hbe,?_⟩
  have hh := (boundary_iff hm.full hm.pos).mpr hm.lost
  rw [he] at hh
  intro S hs
  obtain ⟨x,y,hx,hy,hg⟩ := hh S hs
  refine ⟨D *ᵥ x,y,?_,hy,?_⟩
  · rwa [mulVec_mulVec]
  rwa [mulVec_mulVec]

/-- The input of this test is an isometry and a finite list of row choices.
All prices are determined before testing for failure of the full family. -/
def Bad (V : Frame n r) (T : Finset (Finset (Fin n))) : Prop :=
  Vᵀ * V = 1 ∧ T.card = n ∧ (∀ S ∈ T, S.card = r) ∧
    Best V T (price V T) ∧ (∀ i, 0 < price V T i) ∧
    (∑ i, price V T i) < 1 ∧ Boundary V (price V T)

theorem extremal_bad {B : Frame n r} {d : Fin n → ℝ} (he : Extremal B d) :
    ∃ (V : Frame n r) (T : Finset (Finset (Fin n))), Bad V T := by
  obtain ⟨V,T,hv,_,hT,hc,hb,hp,ho⟩ := frame he.minimum he.posRank
  refine ⟨V,T,?_⟩
  rw [Bad,hp]
  exact ⟨hv,hc,fun S hs => (mem_tight.mp (hT hs)).1,hb,he.minimum.pos,he.budget,ho⟩

theorem bad_fails {V : Frame n r} {T : Finset (Finset (Fin n))}
    (hr : 1 ≤ r) (hb : Bad V T) : ¬ Weighted r := by
  obtain ⟨hv,_,_,_,hp,ht,ho⟩ := hb
  have hi : Function.Injective V.mulVec := by
    intro x y he
    simpa only [mulVec_mulVec,hv,one_mulVec] using congrArg Vᵀ.mulVec he
  obtain ⟨B,hB,hf⟩ := positive_boundary hi hp ho
  exact (failing_iff.mp ⟨hr,_,ht,threshold_of_lost hB hp hf⟩).2

theorem failure_iff :
    ¬ Original ↔ ∃ (r n : ℕ) (V : Frame n r) (T : Finset (Finset (Fin n))),
      3 ≤ r ∧ 2*r ≤ n ∧ n ≤ r*(r+1)/2 ∧ Bad V T := by
  constructor
  · intro h
    obtain ⟨k,m,B,d,he⟩ := minimum_exists h
    obtain ⟨V,T,hb⟩ := extremal_bad he
    exact ⟨k,m,V,T,he.rank,he.size,he.upper,hb⟩
  rintro ⟨k,_,_,_,hk,_,_,hb⟩ h
  exact bad_fails (by omega) hb (weighted_of_original h (by omega))

end RA18.Weight.Decoder
