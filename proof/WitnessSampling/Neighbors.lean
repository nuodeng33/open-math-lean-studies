module

public import WitnessSampling.Collision

@[expose] public section
namespace MultiplicationBudget.WitnessSampling
open WitnessRows Finset
noncomputable section

open scoped BigOperators Pointwise
variable {A D : Finset ℤ} {h R : ℕ} {w : Quad} {i j k : Fin h}

variable {f : Draw h D} {p q : Index h}

def three (p : Index h) : Finset (Index h) :=
  let a := p.2.1.1
  let b := p.2.1.2
  {p, (p.1,(2*a-b,a),p.2.2), (p.1,(b,2*b-a),p.2.2)}

lemma aligned (hp : Assigned f p) (hq : Assigned f q) (same : q.1 = p.1)
    (share : shares p q) : q ∈ three p := by
  obtain ⟨⟨a,b⟩,sum⟩ := hp
  obtain ⟨⟨x,y⟩,eq⟩ := hq
  rw [same] at x y
  have xx := x.symm.trans a
  have yy := y.symm.trans b
  have top := Prod.ext xx yy
  simp only [three,mem_insert,mem_singleton]
  have ident : q.2.1.1 = p.2.1.1 → q=p :=
    fun _ => Prod.ext same (Prod.ext (Prod.ext (by omega) (by omega)) top)
  rcases share with a'|a'|a'|a'
  · exact .inl (ident a'.symm)
  · exact .inr (.inl (Prod.ext same (Prod.ext (Prod.ext (by dsimp;omega) a'.symm) top)))
  · exact .inr (.inr (Prod.ext same (Prod.ext (Prod.ext a'.symm (by dsimp;omega)) top)))
  exact .inl (ident (by omega))

lemma three_card (p : Index h) : (three p).card ≤ 3 := by
  unfold three
  apply (card_insert_le ..).trans
  exact Nat.add_le_add_right ((card_insert_le ..).trans (by simp)) _

def neighbors (p : Index h) := three p ∪ (three p).image flip

lemma neighbors_card (p : Index h) : (neighbors p).card ≤ 6 :=
  (card_union_le ..).trans (Nat.add_le_add (three_card p) (card_image_le.trans (three_card p)))

theorem conflict (hp : p ∈ kept A R f) (hq : q ∈ kept A R f) (share : shares p q) :
    q ∈ neighbors p := by
  rcases orientation hp hq share with same|rev
  · exact mem_union_left _ (aligned (assigned hp) (assigned hq) same share)
  exact mem_union_right _ (mem_image.mpr
    ⟨flip q,aligned (assigned hp) (assigned hq).flip rev share.flip,rfl⟩)

end
end MultiplicationBudget.WitnessSampling
