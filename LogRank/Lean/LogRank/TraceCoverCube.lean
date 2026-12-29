module

public import LogRank.TraceCoverEvent

/-! Shattering is tested on one cube. A trace approximation there suffices even for a much larger alphabet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TraceCover

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q n r k h d m u l g a : ℕ}
open Angle Real
variable [Fintype X] [Fintype Y] [Fintype Z]
variable {t b c : ℝ} {f : X → Y → Bool} {z : X → Z → ℝ}

section
variable [Fintype I] {s c : I → X → ℝ}

theorem nearby [Nonempty X] (ht : 0 ≤ t) (hd : Small (n*t) z l)
    (hs : decides s) (hc : ∀ i x, Separates (kernel t z) x (s i) (c i x))
    (he : within s c n k) :
    ∃ x, Fintype.card X ≤ 8 * l * (close s k x).card := by
  have ht' : 0 ≤ n*t := by positivity
  obtain ⟨L,h⟩ := bridge ht' z (fair X)
  have hh := (close_sum s L k).trans (h.expected_loss hs hc he)
  rw [h.mass (fair_law X)] at hh
  apply large h hd
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < k+1)
  linarith only [hh]

end

theorem cube {w : (Fin (8*m) → Bool) → Z → ℝ}
    (hm : 0 < m) (ht : 0 ≤ t) (hd : Small (n*t) w ((a+1)^d))
    (hn : 32 ≤ (1+4*c)^n)
    (hc : ∀ (i : Fin (8*m)) (x : Fin (8*m) → Bool),
      x i = true → Separates (kernel t w) x (readBit i) c) :
    2*m ≤ d*height (a+1)+3 := by
  have he (i : Fin (8*m)) (x : Fin (8*m) → Bool) :
      Separates (kernel t w) x (readBit i) (bitPrice c i x) := by
    rw [bitPrice]
    split
    · exact hc i x ‹_›
    exact Separates.baseline (kernel_pos ht w) (g_diag _ _) _
  obtain ⟨x,hx⟩ := nearby ht hd (fun i x => bit_sq (x i)) he (cube_average hn m)
  have hs : (close readBit (m-1) x).card ≤ 2^(6*m) := by
    apply le_trans _ (Corners.ball_size x)
    apply card_le_card
    intro y hy
    have ha := (mem_filter.mp hy).2
    rw [cube_dist] at ha
    exact mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hu := hx.trans (Nat.mul_le_mul
    (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (lt_two_height (a+1)).le d)) hs)
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,show 8=2^3 by decide,
    ← pow_mul,← pow_add,← pow_add] at hu
  have hj := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hu
  rw [Nat.mul_comm d]
  omega

variable {f : X → Fin m → Bool} {P : X → Fin m → Prop}
    {S : Finset X} {D₀ : Finset (Fin m)}

omit [Fintype X] in
theorem vc (ht : 0 ≤ t)
    (hd : ∀ l : (Fin (dimension a d) → Bool) → X, Small (n*t) (z ∘ l) ((a+1)^d)) (hn : 32 ≤ (1+4*c)^n)
    (hc : ∀ i x, P x i → localMask z t x (fun y => signedBit (f y i)) c)
    (hh : Profile.Shattered (spec f P) S D₀) :
    D₀.card ≤ dimension a d := by
  let m' := d*height (a+1)+3
  have hm' : 0 < m' := by unfold m'; omega
  by_contra! hbig
  obtain ⟨j,l,hl⟩ := realize (k := 8*m') hh hbig.le
  have hu (i : Fin (8*m')) (x : Fin (8*m') → Bool) (hx : x i = true) :
      Separates (kernel t (z ∘ l)) x (readBit i) c := by
    have he : readBit i = (fun y => signedBit (f y (j i))) ∘ l :=
      funext fun w => congrArg signedBit (hl w i).1.symm
    rw [he]
    exact ((hc (j i) (l x) ((hl x i).2 hx)).pull l x).separates ht
  have he : 2*m' ≤ m' := cube hm' ht (hd l) hn hu
  omega

end LogRank.TraceCover
