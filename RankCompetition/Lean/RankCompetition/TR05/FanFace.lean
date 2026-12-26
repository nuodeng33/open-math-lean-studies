module

public import RankCompetition.TR05.FanClose

/-!
Choose a corner involving two distinct modes. For each star
neighbor one of the corner's modes is unchanged at that neighbor.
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

structure Face (p : Full n) (S : Finset (Fin d)) where
  e : Coord p S
  f : Coord p S
  q : Cell n S
  ne : e.1 ≠ f.1
  top : (chart p S).mask q = {e,f}

namespace Face
variable {p : Full n} (F : Face p S)

theorem exists_face (p : Full n) (hn : ∀ i, 2 ≤ n i) (hs : 2 ≤ S.card) :
    Nonempty (Face p S) := by
  obtain ⟨q,hq⟩ := quadratic p S hn hs
  obtain ⟨e,f,hne,he⟩ := Finset.card_eq_two.mp hq
  refine ⟨e,f,q,?_,he⟩
  intro h
  apply hne
  exact (bij p S q).2.1
    (show e ∈ (chart p S).mask q by simp [he])
    (show f ∈ (chart p S).mask q by simp [he]) h

theorem diff : F.e ≠ F.f := fun h => F.ne (congrArg Sigma.fst h)

def alt (k : Coord p S) := if k.1 = F.e.1 then F.f.1 else F.e.1
def both := ({F.e.1,F.f.1} : Finset S)

theorem alt_mem (k : Coord p S) : F.alt k ∈ F.both := by
  unfold alt
  split <;> simp [both]

theorem alt_ne (k : Coord p S) : F.alt k ≠ k.1 := by
  unfold alt
  split
  next h => exact fun he => F.ne (h.symm.trans he.symm)
  next h => exact Ne.symm h

theorem moved {k : S} (hk : k ∈ F.both) :
    F.q k ≠ origin p S k := by
  have ht : mask p S F.q = {F.e,F.f} := F.top
  simp only [both,mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl
  · rw [(mem_mask p S F.q F.e).mp (by simp [ht])]
    exact F.e.2.property
  rw [(mem_mask p S F.q F.f).mp (by simp [ht])]
  exact F.f.2.property

theorem split_star (k : Coord p S) : F.q (F.alt k) ≠ star p (origin p S) k (F.alt k) :=
  by rw [star_off p _ _ (F.alt_ne k)]; exact F.moved (F.alt_mem k)

theorem pinpoint {a : Cell n S} {i j : Coord p S}
    (h : star p a j i.1 = star p a i i.1) : j = i := by
  have hi : i.1 = j.1 := by
    by_contra he
    exact star_ne p a i (h.symm.trans (star_off p a j he))
  apply star_inj p a
  funext k
  by_cases hk : k = i.1
  · subst k; exact h
  rw [star_off p a i hk,star_off p a j (fun e => hk (e.trans hi.symm))]

end Face

end RankCompetition.TR05.Fan
