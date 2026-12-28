module

public import LogRank.SquareSlotProduct

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d n : ℕ}

abbrev Op (Z : Type) (d : ℕ) := Matrix (Key Z d) (Key Z d) ℝ
abbrev Bi (Z : Type) (d : ℕ) := Matrix (Key Z d) (Duo Z d) ℝ

def piece (G U : Op Z d) (T : Bi Z d) (p : Pattern n) (f g : Key Z d → ℝ) :=
  p.body U T *ᵥ Moment.tens (read G f p.l) (read G g p.r)

def raw (H : Op Z d) (p : Pattern n) (f g : Key Z d → ℝ) :=
  piece 1 Hᵀ (shared H) p f g

theorem piece_change (G M U : Op Z d) (T : Bi Z d) (p : Pattern n) (f g : Key Z d → ℝ) :
    piece (G*M) U T p f g =
      piece G (U*Mᵀ) (T*kronecker Mᵀ Mᵀ) p f g := by
  rw [piece,piece,read_reshape,read_reshape,← kron_tens,mulVec_mulVec,factor_adjust]

theorem raw_nil (H : Op Z d) (f g : Key Z d → ℝ) (y : Tape (Key Z d) 0) :
    raw H .nil f g y = f (empty Z d) * g (empty Z d) := by
  change (∑ t : PairTape (Key Z d) 0 0, (1 : ℝ) *
    (read 1 f 0 t.1 * read 1 g 0 t.2)) = _
  rw [Fintype.sum_unique,one_mul,read_nil,read_nil]

theorem raw_left (H : Op Z d) (p : Pattern n) (f g : Key Z d → ℝ)
    (i : Key Z d) (y : Tape (Key Z d) n) :
    raw H (.left p) f g (Match.cons i y) = ∑ a, H a i * raw H p (slice f a) g y := by
  erw [raw,piece,Pattern.body,link_apply]
  refine sum_congr rfl fun a _ => congrArg (H a i * ·) ?_
  change (_ *ᵥ fun z : PairTape (Key Z d) p.l p.r =>
    read 1 f (p.l+1) (Match.cons a z.1) * read 1 g p.r z.2) y = _
  simp only [read_step_id]
  rfl

theorem raw_right (H : Op Z d) (p : Pattern n) (f g : Key Z d → ℝ)
    (i : Key Z d) (y : Tape (Key Z d) n) :
    raw H (.right p) f g (Match.cons i y) = ∑ a, H a i * raw H p f (slice g a) y := by
  erw [raw,piece,Pattern.body,link_apply]
  refine sum_congr rfl fun a _ => congrArg (H a i * ·) ?_
  change (_ *ᵥ fun z : PairTape (Key Z d) p.l p.r =>
    read 1 f p.l z.1 * read 1 g (p.r+1) (Match.cons a z.2)) y = _
  simp only [read_step_id]
  rfl

theorem raw_share (H : Op Z d) (p : Pattern n) (f g : Key Z d → ℝ)
    (i : Key Z d) (y : Tape (Key Z d) n) :
    raw H (.share p) f g (Match.cons i y) =
      ∑ a : Duo Z d, shared H i a * raw H p (slice f a.1) (slice g a.2) y := by
  erw [raw,piece,Pattern.body,link_apply]
  refine sum_congr rfl fun a _ => congrArg (shared H i a * ·) ?_
  change (_ *ᵥ fun z : PairTape (Key Z d) p.l p.r =>
    read 1 f (p.l+1) (Match.cons a.1 z.1) * read 1 g (p.r+1) (Match.cons a.2 z.2)) y = _
  simp only [read_step_id]
  rfl

end LogRank.Square
