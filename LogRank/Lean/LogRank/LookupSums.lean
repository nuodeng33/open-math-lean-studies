module

public import LogRank.AffinePins

/-! Hash a binary word by adding one independent symbol for
each set bit. An equality between different words recovers
a missing summand. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

variable {G : Type} [AddCommGroup G] {l q t : ℕ}

abbrev Word (t : ℕ) := Fin t → Bool

def contribution (y : Word t) (a : Fin t → G) (i : Fin t) := if y i then a i else 0

def stamp (a : Fin t → G) (y : Word t) := ∑ i, contribution y a i

theorem recover {a a' : Fin t → G} {y z : Word t} {j : Fin t}
    (hj : y j ≠ z j) (he : ∀ i, i ≠ j → a i = a' i)
    (h : stamp a y = stamp a z) (h' : stamp a' y = stamp a' z) : a = a' := by
  have hs (w : Word t) : stamp a w = (∑ i ∈ univ.erase j, contribution w a' i) +
      contribution w a j := by
    have hm : (∑ i ∈ univ.erase j, contribution w a i) =
        ∑ i ∈ univ.erase j, contribution w a' i :=
      sum_congr rfl (fun i hi => by rw [contribution,contribution,he i (mem_erase.mp hi).1])
    rw [← hm,sum_erase_add _ _ (mem_univ j)]
    rfl
  have hs' (w : Word t) : stamp a' w = (∑ i ∈ univ.erase j, contribution w a' i) +
      contribution w a' j := (sum_erase_add _ _ (mem_univ j)).symm
  rw [hs,hs] at h
  rw [hs',hs'] at h'
  funext i
  by_cases hi : i = j
  · subst i
    cases hy : y j <;> cases hz : z j <;> simp only [contribution,hy,hz,↓reduceIte,Bool.false_eq_true,add_zero] at hj h h' <;> try contradiction
    · exact add_left_cancel (h.symm.trans h')
    exact add_left_cancel (h.trans h'.symm)
  exact he i hi

def Hashes (a : Fin l → Fin t → G) : Prop :=
  ∀ w : Fin t → Word t, ∃ i, ∀ u v, stamp (a i) (w u) = stamp (a i) (w v) → w u = w v

theorem pivot {a : Fin l → Fin t → G} (h : ¬ Hashes a) :
    ∃ (w : Fin t → Word t) (u v j : Fin l → Fin t),
      ∀ i, stamp (a i) (w (u i)) = stamp (a i) (w (v i)) ∧ w (u i) (j i) ≠ w (v i) (j i) := by
  unfold Hashes at h
  push Not at h
  obtain ⟨w,hw⟩ := h
  choose u v he hn using hw
  have hu i : ∃ j, w (u i) j ≠ w (v i) j := Function.ne_iff.mp (hn i)
  choose j hj using hu
  exact ⟨w,u,v,j,fun i => ⟨he i,hj i⟩⟩

end LogRank.Literals
