module

public import LogRank.SymbolGlue

/-! The index and one symbol suffice for a communication protocol. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

variable {G : Type} [AddCommGroup G] {l q t : ℕ}

variable {a : Fin l → Fin t → G}

open LogRankConjecture

variable {I Q : Type} [Fintype I] [Fintype Q]

theorem lookup_rank [Fintype Y] (A : I → Y → Q) :
    (bitMatrix (readAt A)).rank ≤ Fintype.card I * Fintype.card Q := by
  classical
  let L : Matrix (Input I Q) (I × Q) ℝ := Matrix.of fun x j =>
    if x.1 = j.1 then bit (x.2 j.2) else 0
  let B : Matrix (I × Q) Y ℝ := Matrix.of fun j y =>
    if j.2 = A j.1 y then 1 else 0
  have he : bitMatrix (readAt A) = L * B := by
    ext x y
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp [L,B,bit,readAt]
    split <;> simp_all
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (L.rank_le_card_width.trans (by simp))

theorem lookup_protocol [Nonempty I] [Nonempty Q] (A : I → Y → Q) :
    Computes (readAt A) (height (Fintype.card I) + (height (Fintype.card Q)+1)) := by
  choose L hl he using fun i => sendRight (lt_two_height (Fintype.card Q)).le
    (A i) (fun j => Protocol.sendLeft (fun x : Input I Q => x.2 j)
     Protocol.leaf) (d := 1) (fun _ => le_rfl)
  obtain ⟨P,hp,hr⟩ := sendLeft (lt_two_height (Fintype.card I)).le Prod.fst L hl
  refine ⟨P,funext fun x => funext fun y => ?_,hp⟩
  rw [hr,he]
  rfl

abbrev LocalInput (t : ℕ) := Input (Index (count t) t) (Symbol (Fin (rangeSize t)))

def rowLength (t : ℕ) := count t * (t+1)
def symbolLength (t : ℕ) := rangeSize t * 2
def bitLength (t : ℕ) := height (rowLength t) + (height (symbolLength t) + 1)

theorem rigid_full (t : ℕ) [NeZero t] :
    ∃ f : LocalInput t → Word t → Bool, Rigid f ∧ Full f t ∧
    (bitMatrix f).rank ≤ rowLength t * symbolLength t ∧ Computes f (bitLength t) := by
  have ht := NeZero.pos t
  let _ : NeZero (count t) := ⟨by unfold count;omega⟩
  let _ : NeZero (rangeSize t) := ⟨by unfold rangeSize;positivity⟩
  obtain ⟨a,ha⟩ := obtain_hash t (rangeSize t) rfl
  refine ⟨_,fun _ => represent (glue_records a),ha.full,?_,?_⟩
  · simpa [rowLength,symbolLength,Index,Symbol] using lookup_rank (recordAt a)
  simpa [bitLength,rowLength,symbolLength,Index,Symbol] using lookup_protocol (recordAt a)

end LogRank.Literals
