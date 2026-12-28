module

public import LogRank.ColumnProjections

/-! Projection families give inexpensive tables with arbitrary bit
patterns on every small set of columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

variable {U : X → Fin m → Bool} {V : Y → Fin m → Bool}
  {T S : Finset Y} {a : Y → Bool} {t : ℕ}

variable {q l : ℕ}

def count (t : ℕ) := t*t+1
def rangeSize (t : ℕ) := 2*(t*t)

theorem exists_family (t : ℕ) [NeZero t] :
    ∃ z : ArrayOf (Fin (2^t)) (count t) (rangeSize t), Separates z t := by
  have ht := NeZero.pos t
  let _ : NeZero (rangeSize t) := ⟨by unfold rangeSize;positivity⟩
  by_contra! h
  have hh := project_count h
  rw [Fintype.card_fin,rangeSize,mul_pow,← pow_mul] at hh
  have he : count t ≤ t*t := Nat.le_of_not_lt fun hn =>
    (Nat.le_of_mul_le_mul_right hh (by positivity)).not_gt
      (Nat.pow_lt_pow_right (by decide) hn)
  exact (Nat.not_succ_le_self _ he)

abbrev Row (l q : ℕ) := Fin l × (Fin q → Bool)

def table (z : ArrayOf Y l q) (x : Row l q) (y : Y) := x.2 (z x.1 y)

theorem Separates.test [NeZero l] {z : ArrayOf Y l q} (hs : Separates z t)
    (T : Finset Y) (ht : T.card ≤ t) :
    ∃ i, Function.Injective (fun v : ↥T => z i v.val) := by
  classical
  cases isEmpty_or_nonempty ↥T with
  | inl he => exact ⟨0,fun x => isEmptyElim x⟩
  | inr he =>
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := ↥T) (β := Fin t) (by simpa using ht)
    obtain ⟨i,hi⟩ := hs fun a => (Function.invFun e a).val
    refine ⟨i,fun v w h => Subtype.ext ?_⟩
    have hv := hi (e v) (e w)
    simpa only [Function.leftInverse_invFun e.injective v,Function.leftInverse_invFun e.injective w]
      using hv (by simpa only [Function.leftInverse_invFun e.injective v,
        Function.leftInverse_invFun e.injective w] using h)

theorem Separates.full [NeZero l] {z : ArrayOf Y l q} (hs : Separates z t) :
    Full (table z) t := by
  classical
  intro T ht a
  obtain ⟨i,hi⟩ := hs.test T ht
  let p := fun v : ↥T => z i v.val
  let x := Function.extend p (fun v => a v.val) (fun _ => false)
  exact ⟨(i,x),fun j hj => hi.extend_apply (fun v => a v.val) (fun _ => false) ⟨j,hj⟩⟩

end LogRank.Literals
