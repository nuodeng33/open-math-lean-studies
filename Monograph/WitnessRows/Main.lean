module

public import WitnessRows.Adjacent

@[expose] public section
namespace MultiplicationBudget.WitnessRows
open Finset
noncomputable section

open scoped Pointwise
variable {A D C : Finset ℤ} {x y d : ℤ} {M R N : ℕ}

/-- The retained witnesses are oriented. For an already fixed
integer a in A and one assigned value d in D, at most 2R other
values of D can share a in a direct or crossed representation. -/
theorem extraction (ha : A.card = N) (hd : D.card = N) (h : sparse A M)
    (small : 2*N*M ≤ R^2) (bad : 17*(A+D).card < N^2) :
    ∃ W : Finset Quad, 12*N^2 < W.card ∧
      (∀ w ∈ W, w.1.1 ∈ A ∧ w.1.2 ∈ A ∧ w.2.1 ∈ D ∧ w.2.2 ∈ D ∧
        w.1.1 ≠ w.1.2 ∧ w.1.1-w.1.2 = w.2.2-w.2.1) ∧
      ∃ avoid : (ℤ × ℤ) → ℤ → Finset ℤ,
        (∀ q d, (avoid q d).card ≤ 4*R) ∧
        ∀ w ∈ W, ∀ q, touches q w.1 →
          w.2.1 ∈ avoid q w.2.2 ∧ w.2.2 ∈ avoid q w.2.1 := by
  refine ⟨witnesses A D R,many ha hd h small bad,?_,avoid A D R,avoid_card A D R,
    fun _ hw _ hit => (forbidden hw hit).symm⟩
  intro w hw
  obtain ⟨mem,ne,_⟩ := mem_filter.mp hw
  obtain ⟨a,b,d,e,eq⟩ := quad_mem.mp mem
  exact ⟨a,b,d,e,by omega,by omega⟩

/-- Relate the natural pivot multiplicity convention to the
integer row bound without truncated subtraction. -/
theorem natural {S : Finset ℕ} (h : Packing.Multiplicity S M) :
    sparse (S.image (fun j : ℕ => (j:ℤ))) M := by
  intro t ht
  let x := (-t).toNat
  let y := t.toNat
  have eq : (y:ℤ)-x = t := by unfold x y;omega
  have ne : x ≠ y := by omega
  apply le_trans _ (h x y ne)
  apply card_le_card_of_injOn (fun p => (p.1.toNat,p.2.toNat))
  · intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    obtain ⟨a,sa,ea⟩ := mem_image.mp ha
    obtain ⟨b,sb,eb⟩ := mem_image.mp hb
    apply Packing.pair_mem.mpr
    dsimp only
    exact ⟨by rwa [←ea,Int.toNat_natCast],by rwa [←eb,Int.toNat_natCast],by omega⟩
  intro p hp q hq same
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨hc,hd⟩ := mem_product.mp (mem_filter.mp hq).1
  obtain ⟨a,_,ea⟩ := mem_image.mp ha
  obtain ⟨b,_,eb⟩ := mem_image.mp hb
  obtain ⟨c,_,ec⟩ := mem_image.mp hc
  obtain ⟨d,_,ed⟩ := mem_image.mp hd
  simp only [Prod.mk.injEq] at same
  exact Prod.ext (by omega) (by omega)

end
end MultiplicationBudget.WitnessRows
