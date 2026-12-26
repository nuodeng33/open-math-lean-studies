module

public import RankCompetition.NR01.TransferFacePair
public import RankCompetition.NR01.OddGraph

/-! The local rays of a simple lift are obtained directly by
pivoting. All definitions retain the original labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Slice

variable {n r : ℕ} [NeZero n] {p : Pair n r} {x y : LiftVertices p}

def SimpleLift (p : Pair n r) := ∀ z : LiftVertices p, BasisSet p.dir (active z.val)

lemma SimpleLift.rays (hs : SimpleLift p) (hn : 3 ≤ n) (x : LiftVertices p) :
    Nonempty (LocalRays p x) := by
  obtain ⟨D,hd⟩ := directions_of_basis hs
  have aux (i : Fin r) : ∃ (y : LiftVertices p) (k : Fin r), 0 < y.val i ∧
      (x.val i ≠ 0 → y = x) ∧ (∀ j, x.val j = 0 → j ≠ i → y.val j = 0) ∧
      0 < x.val k ∧ (x.val i = 0 → y.val k = 0) := by
    by_cases hi : x.val i = 0
    · obtain ⟨y,_,_,_,hy,hz,k,hk,hk'⟩ := hd.pivot (p.no_ray hn) x (mem_active.mpr hi)
      have h₁ : y.val i ≠ 0 := fun h => hy (mem_active.mpr h)
      have h₂ : x.val k ≠ 0 := fun h => hk' (mem_active.mpr h)
      exact ⟨y,k,(y.property.1.2 i).lt_of_ne h₁.symm,fun h => (h hi).elim,
        fun j h he => mem_active.mp (hz j (mem_active.mpr h) he),
        (x.property.1.2 k).lt_of_ne h₂.symm,fun _ => mem_active.mp hk⟩
    have hp := (x.property.1.2 i).lt_of_ne (Ne.symm hi)
    exact ⟨x,i,hp,fun _ => rfl,fun _ h _ => h,hp,id⟩
  choose y k h₀ h₁ h₂ h₃ h₄ using aux
  exact ⟨⟨y,k,h₀,h₁,h₂,h₃,h₄⟩⟩

namespace LocalRays

variable (R : LocalRays p x)

lemma linked {i} (hi : x.val i = 0) : Linked x (R.next i) :=
  ⟨i,mem_active.mpr hi,fun h => (R.rise i).ne' (mem_active.mp h),
    fun j hj he => mem_active.mpr (R.keeps i j (mem_active.mp hj) he)⟩

lemma moved {i} (hi : x.val i = 0) (h : y.val i ≠ 0)
    (hy : ∀ k, x.val k = 0 → k ≠ i → y.val k = 0) : y = R.next i :=
  same_ray (mem_active.mpr hi) (fun he => h (mem_active.mp he))
    (fun he => (R.rise i).ne' (mem_active.mp he))
    (fun k hk he => mem_active.mpr (hy k (mem_active.mp hk) he))
    (fun k hk he => mem_active.mpr (R.keeps i k (mem_active.mp hk) he))

lemma sole_drop (hs : SimpleLift p) {i} (hi : x.val i = 0)
    {k} (hk : x.val k ≠ 0) (hk' : (R.next i).val k = 0) : k = R.drop i := by
  obtain ⟨l,_,_,ht⟩ := (R.linked hi).reverse
    ((hs x).card.trans (hs (R.next i)).card.symm)
  have hkl : k = l := by
    by_contra he
    exact hk (mem_active.mp (ht k (mem_active.mpr hk') he))
  have hdl : R.drop i = l := by
    by_contra he
    exact (R.starts i).ne' (mem_active.mp (ht _ (mem_active.mpr (R.ends i hi)) he))
  exact hkl.trans hdl.symm

end LocalRays
end RankCompetition.NR01.Transfer
