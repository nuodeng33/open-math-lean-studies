module

public import LogRank.SymbolSteps

/-! Every compatible choice of symbols is induced by a single word.
The last address simultaneously separates a specified short list. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

variable {G : Type} [AddCommGroup G] {l q t : ℕ}

variable {a : Fin l → Fin t → G}

variable [NeZero l]

theorem glue_records (a : Fin l → Fin t → G) : Glue (recordAt a) := by
  intro p h
  let y := fun i : Fin t => (p (0,i.castSucc)).2
  have hletters (i : Fin l) (s : Fin (t+1)) : (p (i,s)).2 = letter y s := by
    refine Fin.lastCases ?_ (fun j => ?_) s
    · exact self_check h Prod.snd _ (fun z => by simp [recordAt,letter])
    simp only [letter,Fin.val_castSucc,dite_eq_left j.isLt]
    exact share h (j := (0,j.castSucc)) Prod.snd Prod.snd (fun _ => rfl)
  use y
  rintro ⟨i,s⟩
  induction s using Fin.induction with
  | zero =>
    exact Prod.ext ((self_check h (i := (i,0)) Prod.fst 0 (index_zero i)).trans
      (index_zero _ _).symm) (hletters i 0)
  | succ j ih =>
    have he := share h (i := (i,j.succ)) (j := (i,j.castSucc))
      Prod.fst (nextSum (a i) j) (index_advance (a := a) i j)
    rw [ih] at he
    exact Prod.ext (he.trans (index_advance i j y).symm) (hletters i j.succ)

theorem Hashes.full (ha : Hashes a) : Full (readAt (recordAt a)) t := by
  classical
  intro T ht b
  cases isEmpty_or_nonempty ↥T with
  | inl he => exact ⟨((0,0),flatWord _ false),fun j hj => isEmptyElim (⟨j,hj⟩ : ↥T)⟩
  | inr he =>
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := ↥T) (β := Fin t) (by simpa using ht)
    obtain ⟨i,hi⟩ := ha fun u => (Function.invFun e u).val
    let p := fun v : ↥T => stamp (a i) v.val
    have hp : Function.Injective p := by
      intro v w h
      apply Subtype.ext
      have hh := hi (e v) (e w)
      simpa only [Function.leftInverse_invFun e.injective v,Function.leftInverse_invFun e.injective w]
        using hh (by simpa only [Function.leftInverse_invFun e.injective v,
          Function.leftInverse_invFun e.injective w] using h)
    let u := Function.extend p (fun w => b w.val) (fun _ => false)
    refine ⟨((i,Fin.last t),fun v => u v.1),fun j hj => ?_⟩
    change u (recordAt a (i,Fin.last t) j).1 = _
    rw [index_final]
    exact hp.extend_apply (fun w => b w.val) (fun _ => false) ⟨j,hj⟩

end LogRank.Literals
