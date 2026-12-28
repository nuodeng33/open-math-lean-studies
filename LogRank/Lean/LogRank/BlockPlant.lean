module

public import LogRank.BlockBoard

/-! Plant an identity submatrix by leaving exactly the threshold number of slots free. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


def invert (x : Letter) : Letter := (!x.1,!x.2)

theorem apart_invert (x y : Letter) : apart x (invert y) ↔ x = y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> simp [apart,invert]

variable {S : Finset (Fin n)}

def plant (i : Fin n) (x : ↥S → Letter) : Square n := fun a b =>
  if a = i then if hb : b ∈ S then x ⟨b,hb⟩ else quiet else quiet

theorem distinct (i : Fin n) (x y : ↥S → Letter) (a b : Fin n)
    (h : apart (plant i x a b) (plant i y a b)) : a = i ∧ b ∈ S := by
  by_cases ha : a = i
  · refine ⟨ha,?_⟩
    by_contra hb
    simp [plant,ha,hb,apart] at h
  simp [plant,ha,apart] at h

theorem planted (B : Board n) (hn : 0 < n) (i : Fin n) (hs : n = 64*S.card)
    (x y : ↥S → Letter) :
    relation B (plant i x) (plant i (invert ∘ y)) = true ↔ x = y := by
  constructor
  · intro h
    obtain ⟨u,hu,ht,_⟩ := (relation_iff _ _ _).mp h
    have hh (b) (hb : b ∈ u.2) : u.1 = i ∧ b ∈ S :=
      distinct _ _ _ _ _ ((ht b).mpr hb)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < u.2.card by omega)
    have hi := (hh b hb).1
    have he : u.2 = S :=
      eq_of_subset_of_card_le (fun a ha => (hh a ha).2) (by omega)
    funext p
    have hp := (ht p.val).mpr (he.symm ▸ p.property)
    rw [hi] at hp
    simpa [plant,p.property,apart_invert] using hp
  intro he
  subst y
  apply rich_relation B i S hs.le
  intro a b
  refine ⟨distinct _ _ _ _ _,?_⟩
  rintro ⟨rfl,hb⟩
  simp [plant,hb,apart_invert]

theorem rank_floor (B : Board n) (hn : n = 64*m) (hm : 0 < m) :
    4^m ≤ (bitMatrix (relation B)).rank := by
  classical
  let e : Fin m ↪ Fin n := Fin.castLEEmb (by omega)
  let S : Finset (Fin n) := univ.image e
  have hs : S.card = m := by simp [S,card_image_of_injective _ e.injective]
  let i : Fin n := ⟨0,by omega⟩
  let a (x : ↥S → Letter) := plant i x
  let b (y : ↥S → Letter) := plant i (invert ∘ y)
  have he : (bitMatrix (relation B)).submatrix a b = 1 := by
    ext x y
    change (if relation B (plant i x) (plant i (invert ∘ y)) then (1:ℝ) else 0) = _
    simp only [Matrix.one_apply,planted (S := S) B (by omega) i (by omega)]
  have hr := (bitMatrix (relation B)).rank_submatrix_le a b
  rw [he,Matrix.rank_one,Fintype.card_fun,Fintype.card_coe,hs] at hr
  exact hr

end LogRank.BlockLift
