module

public import RankCompetition.TR05.JetChart
public import RankCompetition.TR05.GroupBlock

/-!
Passing from unrestricted entries to one amplitude and a fixed affine pivot in each mode.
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

abbrev Digit (n : Fin d → ℕ) (S : Finset (Fin d)) := Σ j : S, Fin (n j)

def raw (n : Fin d → ℕ) (S : Finset (Fin d)) (q : Cell n S) :
    Finset (Digit n S) := univ.filter fun k => q k.1 = k.2

@[simp] theorem mem_raw (q : Cell n S) (k : Digit n S) :
    k ∈ raw n S q ↔ q k.1 = k.2 := by simp [raw]

theorem raw_grid {R : Type} [CommMonoid R] (q : Cell n S) (f : Digit n S → R) :
    ∏ j ∈ raw n S q, f j = ∏ i : S, f ⟨i,q i⟩ := by
  symm
  refine prod_nbij (fun i : S => (⟨i,q i⟩ : Digit n S)) (by simp)
    (fun _ _ _ _ h => congrArg Sigma.fst h) ?_ (fun _ _ => rfl)
  rintro ⟨j,k⟩ hk
  refine ⟨j,mem_univ _,?_⟩
  have e : q j = k := (mem_raw ..).mp hk
  subst k
  rfl

def gauge {R : Type} [CommMonoid R] (p : Full n) (f g : Digit n S → R) :
    Option (Coord p S) → R
  | none => ∏ j : S, f ⟨j,p j⟩
  | some k => g ⟨k.1,p k.1⟩ * f ⟨k.1,k.2.val⟩

theorem gauge_grid {R : Type} [CommMonoid R] (p : Full n)
    (q : Cell n S) (f g : Digit n S → R) (h : ∀ k, g k * f k = 1) :
    ∏ j ∈ radialMask (chart p S) q, gauge p f g j = ∏ j ∈ raw n S q, f j := by
  let z (i : S) := g ⟨i,p i⟩ * f ⟨i,q i⟩
  have h₀ : ∏ i ∈ moved p S q, z i = ∏ i, z i := by
    apply prod_subset (subset_univ _)
    intro i _ hi
    have he : q i = p i := by simpa [moved] using hi
    unfold z
    rw [he,h]
  have h₁ : ∏ j ∈ mask p S q, gauge p f g (some j) = ∏ i, z i := by
    rw [← h₀]
    obtain ⟨a,b',c⟩ := bij p S q
    refine prod_nbij _ (fun i hi => a hi) b' c ?_
    rintro ⟨i,v⟩ hi
    have he : q i = v.val := (mem_mask ..).mp hi
    simp [gauge,z,he]
  rw [radialMask,prod_insertNone]
  change (∏ j : S, f ⟨j,p j⟩) * (∏ j ∈ mask p S q, gauge p f g (some j)) = _
  rw [h₁,← prod_mul_distrib,raw_grid]
  refine prod_congr rfl fun i _ => ?_
  unfold z
  rw [← mul_assoc,mul_comm (f _),h,one_mul]

end RankCompetition.TR05.Jet
