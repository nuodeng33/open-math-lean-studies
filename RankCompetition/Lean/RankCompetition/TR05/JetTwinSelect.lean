module

public import RankCompetition.TR05.JetTwinCore

/-!
Pick a third largest axis; ties are allowed throughout.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Twin
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
variable {d t k r c : ℕ} {n : Fin d → ℕ} {S T : Finset (Fin d)} {p : Full n} {i : Fin d}

open Replicate Circuit Plane

theorem choose_axes (n : Fin d → ℕ) (hd : 3 ≤ d) (y z : Fin d) (yz : y ≠ z) :
    ∃ (A : Finset (Fin d)) (B : Three A), A.card=3 ∧ B.x.val = y ∧ B.y.val = z ∧
      ∀ i ∈ Aᶜ, n i ≤ n B.z := by
  let E := (univ.erase y).erase z
  have hE : E.Nonempty := card_pos.mp (by simp [E,yz.symm];omega)
  obtain ⟨x,hx,hm⟩ := exists_max_image E n hE
  have xy : x ≠ y := (mem_erase.mp (mem_erase.mp hx).2).1
  have xz : x ≠ z := (mem_erase.mp hx).1
  let A : Finset (Fin d) := {y,z,x}
  let B : Three A := ⟨⟨y,by simp [A]⟩,⟨z,by simp [A]⟩,⟨x,by simp [A]⟩,
    fun he => yz (congrArg Subtype.val he),fun he => xy.symm (congrArg Subtype.val he),
    fun he => xz.symm (congrArg Subtype.val he),by
      ext j
      simp only [mem_univ,mem_insert,mem_singleton,Subtype.ext_iff,true_iff]
      exact (show j.val = y ∨ j.val = z ∨ j.val = x from
        by simpa only [A,mem_insert,mem_singleton] using j.property)⟩
  refine ⟨A,B,by simp [A,xy.symm,xz.symm,yz],rfl,rfl,?_⟩
  intro i hi
  apply hm
  simp [A] at hi
  simp [E,hi]

theorem ordinary_bound (hn : ∀ j, 2 ≤ n j) (B : Three S) (he : n B.x=n B.y) :
    (∑ j ∈ S, (n j-1)) = n B.y+n B.y+n B.z-3 ∧
    (∏ j ∈ S, n j) = n B.y*n B.y*n B.z := by
  obtain ⟨hu,hv⟩ := MaxAxis.three_dims n B
  have := hn B.y
  have := hn B.z
  rw [hu,hv,he]
  exact ⟨by omega,rfl⟩

end Twin

end RankCompetition.TR05.Jet
