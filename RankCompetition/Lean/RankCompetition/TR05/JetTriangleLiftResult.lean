import RankCompetition.TR05.JetTriangleLiftFinish

/-!
A dimension-only condition at all orders. The two largest dimensions may differ.
-/

set_option autoImplicit false
noncomputable section
open Module Finset NLA.Statements.TR06 NLA.TR06.Segre
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open scoped Classical

namespace RankCompetition.TR05.Jet
open Plane Replicate
variable {d r : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

namespace Triangle.Lift

theorem sorted (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (B : Three S) (hs : S.card=3) (ha : n B.z ≤ n B.x) (hb : n B.x < n B.y)
    (hz : ∀ j, n j ≤ n B.y) (hw : n B.y+2 ≤ n B.x+n B.z)
    (hm : ∀ j ∈ Sᶜ, n j ≤ n B.z) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  rcases hd.eq_or_lt with h|h
  · have hu : S=univ := eq_univ_of_card S (by simp [hs,← h])
    subst S
    exact Triangle.triple Triangle.checked hd hn hr hg B ha hb hw
  have hc : 3 ≤ n B.z := by omega
  by_cases h₁ : 24*n B.y ≤ n B.x*n B.z
  · let p : Entry n := fun i => ⟨0,by have := hn i;omega⟩
    have he : n B.x ≠ 8 ∨ n B.y ≠ 9 ∨ n B.z ≠ 8 := by
      by_contra! he
      rw [he.1,he.2.1,he.2.2] at h₁
      omega
    have h₀ := enter p hn B hc ha hb hw he Triangle.checked
    obtain ⟨hh,hf⟩ := index_eq hn B
    refine of_large_core hd hn hr hg B.y hz (by omega) hs.ge (by omega) ?_ p ?_
    · rw [hf,sq]
      nlinarith only [Nat.mul_le_mul_right (n B.y) h₁]
    rw [hf,hh,show n B.x+n B.y+n B.z-3+1=n B.x+n B.y+n B.z-2 by omega]
    exact Twin.enlarge h₀ (by unfold budget;split <;> omega)
  have hz' : n B.z ≤ 47 := by
    by_contra! ht
    have := Nat.mul_le_mul_left (n B.x) (show 48 ≤ n B.z by omega)
    omega
  by_cases he : 96 ≤ n B.x
  · exact varying h hn hr hg B hs ha hb hz hw hm (.inr ⟨he,hz'⟩)
  rcases tested (n B.x) (by omega) (by omega) (n B.y) (n B.z) hc ha hz' hb hw
    (by omega) with hu|hu
  · exact varying h hn hr hg B hs ha hb hz hw hm (.inl hu)
  exact finite_range h hn hr hg B hs ha hb hz hw hm hu

end Triangle.Lift

/-- If the largest two axes and any third axis satisfy the triangle
inequality on projective dimensions with a unit to spare, the two
expectation statements hold at every admissible rank. -/
theorem triangle_axes (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (x y z : Fin d) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hz : ∀ i, n i ≤ n z) (hw : n z+2 ≤ n x+n y) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  have hy : (univ.erase z).Nonempty := ⟨y,mem_erase.mpr ⟨yz,mem_univ _⟩⟩
  obtain ⟨w,h₀,hm⟩ := exists_max_image (univ.erase z) n hy
  have hwz := (mem_erase.mp h₀).1
  rcases (hz w).eq_or_lt with he|he
  · exact equal_maximum hd hn hr hg w z hwz he hz
  obtain ⟨S,B,hs,hx,hy',ho⟩ := Twin.choose_axes n hd w z hwz
  have ha (i) (hi : i ≠ z) : n i ≤ n w := hm _ (mem_erase.mpr ⟨hi,mem_univ _⟩)
  have hb (i) (hi : i ≠ z) (hi' : i ≠ w) : n i ≤ n B.z := by
    by_cases hu : i ∈ S
    · have h := mem_univ (⟨i,hu⟩ : S)
      simp only [B.all,mem_insert,mem_singleton,Subtype.ext_iff,hx,hy',hi,hi',false_or] at h
      rw [h]
    exact ho i (mem_compl.mpr hu)
  have ht : n z+2 ≤ n w+n B.z := by
    by_cases e : x=w
    · subst x
      have h := hb _ yz xy.symm
      omega
    have h := hb _ xz e
    have h' := ha _ yz
    omega
  have hh : B.z.val ≠ z := fun h => B.yz (Subtype.ext (hy'.trans h.symm))
  apply Triangle.Lift.sorted hd hn hr hg B hs _ _ _ _ ho
  · rw [hx];exact ha _ hh
  · rw [hx,hy'];exact he
  · rw [hy'];exact hz
  rw [hx,hy'];exact ht

/-- A format-only sufficient condition for TR-05, without any bound on
the order, the dimensions or the admissible rank. -/
theorem triangle_all (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r)
    (hw : ∀ z, (∀ i, n i ≤ n z) → ∃ x y, x≠y ∧ x≠z ∧ y≠z ∧ n z+2 ≤ n x+n y) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  obtain ⟨z,_,h⟩ := exists_max_image univ n
    (show (univ : Finset (Fin d)).Nonempty from
      ⟨⟨0,by omega⟩,mem_univ _⟩)
  have hz : ∀ i, n i ≤ n z := fun i => h i (mem_univ i)
  obtain ⟨x,y,xy,xz,yz,h₀⟩ := hw z hz
  exact triangle_axes hd hn hr hg x y z xy xz yz hz h₀

end RankCompetition.TR05.Jet
