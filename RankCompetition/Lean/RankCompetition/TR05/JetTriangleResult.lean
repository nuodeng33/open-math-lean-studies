import RankCompetition.TR05.JetTriangleCore
import RankCompetition.TR05.JetTwinComplete
import RankCompetition.TR05.JetTriangleAll

/-!
Apply the row assignments to the two means under the original induced-volume law.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet
open Plane Replicate
variable {d r : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

/-- All admissible three-way formats with largest factor at most
the sum of the others minus two, including equality. -/
theorem triangle_three {n : Fin 3 → ℕ} (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (hw : ∀ j, 2*n j+2 ≤ ∑ i, n i) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨T,hx,hy⟩ := MaxAxis.order n (show (univ : Finset (Fin 3)).card=3 by simp)
  have hs : (∑ j, n j) = n T.x+n T.y+n T.z := by
    rw [← sum_attach]
    simp [attach_eq_univ,T.all,T.xy,T.xz,T.yz,add_assoc]
  have hz (i) : n i ≤ n T.z := by
    let u : ↥(univ : Finset (Fin 3)) := ⟨i,mem_univ _⟩
    have hb := mem_univ u
    rw [T.all,mem_insert,mem_insert,mem_singleton] at hb
    change n u.val ≤ _
    rcases hb with h|h|h
    · rw [h];omega
    · rw [h];omega
    rw [h]
  rcases hy.eq_or_lt with hy|hy
  · exact two_equal_largest_triple hn hr hg T.y T.z
      (fun he => T.yz (Subtype.ext he)) hy hz
  have hu := hw T.z
  rw [hs] at hu
  let B := MaxAxis.flip23 (MaxAxis.flip12 T)
  exact Triangle.triple Triangle.checked (by decide) hn hr hg B hx hy
    (show n T.z+2 ≤ n T.y+n T.x by omega)

/-- No restriction on the number of remaining axes. -/
theorem triangle_many (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (x y z : Fin d) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hc : 48 ≤ n x) (hxy : n x ≤ n y) (hyz : n y ≤ n z)
    (hm : ∀ i, n i ≤ n z) (hw : n z+2 ≤ n x+n y) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  rcases hyz.eq_or_lt with he|he
  · exact equal_maximum hd hn hr hg y z yz he hm
  let A : Finset (Fin d) := {y,z,x}
  let B : Three A := ⟨⟨y,by simp [A]⟩,⟨z,by simp [A]⟩,⟨x,by simp [A]⟩,
    fun e => yz (congrArg Subtype.val e),fun e => xy.symm (congrArg Subtype.val e),
    fun e => xz.symm (congrArg Subtype.val e),by
      ext j
      simp only [mem_univ,mem_insert,mem_singleton,Subtype.ext_iff,true_iff]
      exact (show j.val = y ∨ j.val = z ∨ j.val = x from
        by simpa only [A,mem_insert,mem_singleton] using j.property)⟩
  have hs : A.card=3 := by simp [A,xy.symm,xz.symm,yz]
  exact Triangle.many Triangle.checked hd hn hr hg B hs hxy he hm
    (show n z+2 ≤ n y+n x by omega) hc

end RankCompetition.TR05.Jet
