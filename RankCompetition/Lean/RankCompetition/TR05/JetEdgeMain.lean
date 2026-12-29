import RankCompetition.TR05.JetEdgeFinish
import RankCompetition.TR05.JetTriangleLiftResult

/-!
Strict balance in all orders under the original induced-volume law.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet
open Plane Replicate
variable {d r : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

namespace Edge
open Twin.Test (Axes height prod upper)
open Triangle.Lift (width mass cap)
variable {l : List ℕ} {s a b c u w : ℕ}

theorem ordered (hd : 3≤d) (n : Fin d → ℕ) (z : Fin d) :
    ∃ (S : Finset (Fin d)) (B : Three S), B.z.val=z ∧ n B.x ≤ n B.y ∧
      ∀ j∈Sᶜ, n j ≤ n B.x := by
  obtain ⟨i,hi,hm⟩ := exists_max_image (univ.erase z) n (card_pos.mp (by simp;omega))
  obtain ⟨S,V,_,hx,hy,h⟩ := Twin.choose_axes n hd i z (mem_erase.mp hi).1
  refine ⟨S,MaxAxis.flip12 (MaxAxis.flip23 V),hy,?_,h⟩
  change n V.z ≤ n V.x
  rw [hx]
  exact hm _ (mem_erase.mpr ⟨fun h => V.yz (Subtype.ext (hy.trans h.symm)),mem_univ _⟩)

theorem long_or_triangle (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (B : Three S) (hz : ∀ i, n i ≤ n B.z)
    (h : n B.z + 2 ≤ n B.x+n B.y) : InfiniteMean n r ∧ FiniteAngularMean n r :=
  triangle_axes hd hn hr hg B.x B.y B.z
    (fun e => B.xy (Subtype.ext e)) (fun e => B.xz (Subtype.ext e)) (fun e => B.yz (Subtype.ext e))
    hz h

end Edge

/-- At every order, the longest dimension may be as large as the sum
of the remaining projective dimensions minus one. -/
theorem below_half (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (z : Fin d) (hz : ∀ j, n j ≤ n z)
    (hl : n z < heightAt n z) : InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨S,B,rfl,hab,hm⟩ := Edge.ordered hd n z
  by_cases hc : n B.z+2 ≤ n B.x+n B.y
  · exact Edge.long_or_triangle hd hn hr hg B hz hc
  have hd' : 4 ≤ d := by
    by_contra! ht
    have hs : S.card=3 := by
      have h₁ := congrArg Finset.card B.all
      simpa [B.xy,B.xz,B.yz] using h₁
    have hall : S=univ := eq_univ_of_card S (by simp [hs];omega)
    have hu : (∑ j∈Sᶜ, (n j-1))=0 := by simp [hall]
    have := (Edge.dimensions hn B hu).2.2
    omega
  exact Edge.strict_long hd' hn hr hg B hz hab (by omega) hl hm

/-- Each factor dimension is less than half the affine tangent dimension.
No gap at the rank limit is required. -/
theorem strict_balance (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (hl : ∀ i, 2*n i < 1+∑ j,(n j-1)) : InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨z,_,h⟩ := exists_max_image univ n (show (univ : Finset (Fin d)).Nonempty from
    ⟨⟨0,by omega⟩,mem_univ _⟩)
  have := hn z
  have h₁ := hl z
  rw [← add_sum_erase univ (fun j => n j-1) (mem_univ z)] at h₁
  exact below_half hd hn hr hg z (fun j => h j (mem_univ _)) (by unfold heightAt;omega)

end RankCompetition.TR05.Jet
