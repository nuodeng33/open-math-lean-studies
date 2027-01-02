module

public import LogRank.MicaSlab
public import LogRank.MicaToll

/-! One logarithmic potential monitors every prescribed pair of a fixed and a variable filter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square
variable {I H J T X : Type} [Fintype I] [Fintype H] [Fintype J] [Fintype T]
    {A B C D P Q : Matrix I I ℝ} {U : Matrix I H ℝ} {V : Matrix I J ℝ}
    {v w : I → ℝ} {n m d k : ℕ} {a b c t R ε : ℝ}
variable {W : X → Matrix I H ℝ} {dir : X → I → ℝ} {p : Packet I}
    {old F G : T → Matrix I I ℝ} {τ : T → ℝ} {N : ℕ} {B₀ : ℝ} {z : Fin n → X}

def Fits (U : Matrix I H ℝ) (τ : T → ℝ) (F : T → Matrix I I ℝ) :=
  ∀ j, Shrink U (τ j) (F j)

omit [Fintype T] in
theorem filters (U : Matrix I H ℝ) (hτ : ∀ j, 0 < τ j) :
    ∃ F : T → Matrix I I ℝ, Fits U τ F := by
  choose G hG using fun j => shrink_exists U (hτ j)
  exact ⟨G,hG⟩

def potential (d : ℕ) (ε : ℝ) (p : Packet I) (old F : T → Matrix I I ℝ) :=
  ∑ j, (log (score d ε p (old j + F j)) - log ε)

def ceiling (T : Type) [Fintype T] (d : ℕ) (ε : ℝ) (p : Packet I) :=
  (Fintype.card T:ℝ) * (log (upper d ε p) - log ε)

structure Fixed (old : T → Matrix I I ℝ) : Prop where
  pos : ∀ j, (old j).PosSemidef
  rest : ∀ j, (1-old j).PosSemidef

omit [Fintype T] in
theorem Fits.fixed (h : Fits U τ F) : Fixed F :=
  ⟨fun i => shrink_pos (h i),fun i => shrink_neg (h i)⟩

theorem potential_low (hε : 0 < ε) (ho : Fixed old) (h : Fits U τ F)
    (p : Packet I) (d : ℕ) : 0 ≤ potential d ε p old F :=
  Finset.sum_nonneg fun i _ => sub_nonneg.mpr (log_le_log hε (score_lower
    ((ho.pos i).add (h.fixed.pos i)) p d ε))

theorem potential_high (hε : 0 < ε) (ho : Fixed old) (h : Fits U τ F)
    (p : Packet I) (d : ℕ) : potential d ε p old F ≤ ceiling T d ε p := by
  have h₀ : (∑ _i : T, (log (upper d ε p) - log ε)) = ceiling T d ε p := by
    simp [ceiling,mul_sub]
  rw [← h₀]
  apply sum_le_sum
  intro i _
  have hp := (ho.pos i).add (h.fixed.pos i)
  have hr : ((2:ℝ) • (1 : Matrix I I ℝ) - (old i + F i)).PosSemidef := by
    rw [two_smul,show ∀ a b c : Matrix I I ℝ, a+a-(b+c) = (a-b)+(a-c) from
      fun _ _ _ => by abel]
    exact (ho.rest i).add (h.fixed.rest i)
  exact sub_le_sub (log_le_log (hε.trans_le (score_lower hp _ _ _))
    (score_upper hp hr _ _ _)) le_rfl

end LogRank.Mica
