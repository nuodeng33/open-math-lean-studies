import KSFinalAdLimit

namespace KSFinal
noncomputable section
namespace AdditiveCost
open scoped Classical
variable {G : Type} [AddCommGroup G]

theorem additive_iff {S : Set (G×ℝ)} (h0 : ((0:G),0)∈S)
    (ha : ∀ {u v}, u∈S → v∈S → u+v∈S) (hf : Filled S) :
    (∃ p : G →+ ℝ, ∀ x t,(x,t)∈S → t≤p x) ↔ (∀ r,((0:G),r)∈S → r≤0) := by
  constructor
  · rintro ⟨p,hp⟩ r hr
    simpa only [map_zero] using hp 0 r hr
  intro h
  obtain ⟨T,ht,hm⟩ := maximal (show Valid S from ⟨h0,ha,h⟩)
  have hg : Filled T := fun x => (hf x).imp fun _ hy => ht hy
  let p : G →+ ℝ :=
    { toFun := height T, map_zero' := height_zero hm.1 hg, map_add' := height_add hm hg }
  exact ⟨p,fun _ _ hx => height_upper hm.1 hg (ht hx)⟩

/-- An additive cost relation covers the group. A given element
    may have any number of different realizations with different costs. -/
structure System (C : G→ℝ→Prop) : Prop where
  empty : C 0 0
  plus : ∀ {x y c d}, C x c → C y d → C (x+y) (c+d)
  full : ∀ x, ∃ c, C x c

variable {C : G→ℝ→Prop} {ι : Type} (x : ι→G) (b : ι→ℝ)

def requests (I : Multiset ι) := (I.map x).sum
def returns (I : Multiset ι) := (I.map b).sum

theorem requests_add (I J : Multiset ι) : requests x (I+J)=requests x I+requests x J := by
  simp [requests]

theorem returns_add (I J : Multiset ι) : returns b (I+J)=returns b I+returns b J := by
  simp [returns]

def record (C : G→ℝ→Prop) (x : ι→G) (b : ι→ℝ) : Set (G×ℝ) :=
  {w | ∃ I : Multiset ι, ∃ y c, C y c ∧ w=(requests x I-y,returns b I-c)}

theorem System.free (h : System C) : ((0:G),0)∈record C x b :=
  ⟨0,0,0,h.empty,by simp [requests,returns]⟩

theorem System.cover (h : System C) : Filled (record C x b) := by
  intro g
  obtain ⟨c,hc⟩ := h.full (-g)
  exact ⟨-c,0,-g,c,hc,by simp [requests,returns]⟩

theorem System.join (h : System C) {u v} (hu : u∈record C x b) (hv : v∈record C x b) :
    u+v∈record C x b := by
  obtain ⟨I,y,c,hc,rfl⟩ := hu
  obtain ⟨J,z,d,hd,rfl⟩ := hv
  exact ⟨I+J,y+z,c+d,h.plus hc hd,by
    rw [requests_add,returns_add,Prod.mk_add_mk];apply Prod.ext <;> dsimp <;> abel⟩

end AdditiveCost
end
end KSFinal
