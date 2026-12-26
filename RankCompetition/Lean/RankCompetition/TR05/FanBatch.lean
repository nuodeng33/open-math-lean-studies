module

public import RankCompetition.TR05.FanSupply
public import RankCompetition.TR05.FanBatches
public import RankCompetition.TR05.FanDetect

/-!
Allocate the angular coordinates exactly under the parameter count.
The two colliding labels are in a common batch and agree in every
color except possibly that of the marked coordinate.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

open Vertices
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

variable {r h R c : ℕ} {p : Full n}

theorem numbering [Fintype K] (k : K) (hh : Fintype.card K = h) (hp : 0 < h) :
    ∃ ξ : K ≃ Fin h, (ξ k).val = 0 := by
  let u := Fintype.equivFinOfCardEq hh
  refine ⟨u.trans (Equiv.swap (u k) ⟨0,hp⟩),?_⟩
  rw [Equiv.trans_apply,Equiv.swap_apply_left]

theorem batch (F : Face p S) (H : Labels (Fin r)) (E : Chart M Q) [Fintype M]
    (hr : 2 ≤ r) (hh : 2 ≤ h)
    (h₀ : H.a = ⟨0,by omega⟩) (h₁ : H.b = ⟨1,by omega⟩) (h₂ : Complete H)
    (hk : Fintype.card (Coord p S) = h) (hc : c ≤ Fintype.card M + 1)
    (hd : r + R ≤ Fintype.card (Cell n S))
    (hp : h ≤ R) (hq : h ≤ c) (hw : r*h ≤ c*R)
    (hs : Supply p S (cost h R)) :
    ∃ (x : X (Fin r) (Coord p S)) (y : X (Fin r) M), Detect (chart p S) E H x y := by
  obtain ⟨m,g,w,f,hsum,he,hinj,hpair,hlen,hcap⟩ := Packing.batches hr hh hp hq hw
  obtain ⟨ξ,hξ⟩ := numbering F.e hk (by omega)
  let U (j : Fin m) := univ.filter fun i => g i = j
  let z (i : Fin r) (k : Coord p S) := f i (ξ k)
  have hb (j) : Balanced H (U j) := by simp [Balanced,U,h₀,h₁,he]
  have hcov (i : Fin r) : ∃ j, i ∈ U j := ⟨g i,by simp [U]⟩
  have hz (k : Coord p S) (h : k ≠ F.e) : z H.a k = z H.b k := by
    rw [h₀,h₁]
    exact hpair (ξ k) (fun he' => h (ξ.injective (Fin.ext (he'.trans hξ.symm))))
  have ht (i) : Set.range (z i) = Set.range (f i) := by
    exact Function.Surjective.range_comp ξ.surjective (f i)
  have hv (j : Fin m) : Possible (chart p S) H F.e (U j) (Fin (w j)) := by
    refine of_supply F H _ (hb j) z (fun i => (hinj i).comp ξ.injective) hz
      (by rw [Fintype.card_fin];exact hlen j)
      (by rw [Fintype.card_fin,Fintype.card_fin];exact hd) ?_
      (by rwa [hk,Fintype.card_fin])
    intro b
    simp only [ht,U,filter_filter,Fintype.card_fin]
    exact hcap j b
  let D := Σ j, Fin (w j)
  have hsize : Fintype.card D = c := by simp [D,Fintype.card_sigma,hsum]
  let _ : Nonempty D := Fintype.card_pos_iff.mp (by rw [hsize];omega)
  exact (collect hb hcov hv).detect E h₂ (hsize.le.trans hc)

end RankCompetition.TR05.Fan
