module

public import LogRank.PeriodSmooth

/-! Differences between good translates act as approximate periods for every shifted test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}

variable [AddCommGroup G]
variable {B S : Finset G} {F : G → Matrix J J ℝ} {v : G → J → ℝ}

def delta (k : ℕ) := (2048*((2^k:ℕ):ℝ))⁻¹
def sampled (F : G → Matrix J J ℝ) (B : Finset G) (x : G) (b : B) := F (x+b.val)

theorem shared_probe (hs : ∀ y, (F y)ᵀ = F y)
    {s : Samples k B} (hg : s ∈ good (sampled F B) k)
    {z : Fin (sampleSize (2^k)) → G} {w : G} (he : ∀ i, w + (s i).val = z i)
    (hn : S.Nonempty) (ht : Fintype.card G ≤ t * S.card)
    (hp : 2 * t * Fintype.card J ≤ 2^(2*2^k))
    (hv : ∀ y ∈ S, en (v y) ≤ 1) (a : G) :
    |read S v (sampleAvg F z) a - read S v (smooth B F) (a+w)| ≤ delta k := by
  have hu := good_test (F := sampled F B) (fun y b => hs _) hg hn ht hp v hv (a+w)
  let Q (y : G) := response (sampleAvg F z (y+a)) (v y) -
    response (smooth B F (y+(a+w))) (v y)
  have hh : avg S (fun y => |Q y|) ≤ delta k := by
    apply le_trans _ hu
    apply avg_mono
    intro y _
    have h := sample_eq he F (y+a)
    rw [add_assoc y] at h
    change |Q y| ≤ |response (deviation (fun b : B => F (y+(a+w)+b.val)) s) _|
    rw [h,response_sub]
  unfold read
  rw [← avg_sub]
  exact (show |avg S Q| ≤ avg S (fun y => |Q y|) from by
    rw [avg,avg,abs_div,abs_of_nonneg (show (0:ℝ) ≤ S.card from Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans hh

def Quasi (S : Finset G) (v : G → J → ℝ) (g : G → Matrix J J ℝ) (k : ℕ) (u : G) :=
  ∀ a, read S v g a ≤ read S v g (a+u) + 2 * delta k

theorem periods [Nonempty J] (hG : Spread.Binary G)
    (hs : ∀ y, (F y)ᵀ = F y) (hc : ∀ y, Contractive (F y))
    (hb : B.Nonempty) (hd : Fintype.card G ≤ n*B.card)
    (hn : S.Nonempty) (ht : Fintype.card G ≤ t*S.card)
    (hp : 2 * t * Fintype.card J ≤ 2^(2*2^k))
    (hv : ∀ y ∈ S, en (v y) ≤ 1) :
    ∃ U : Finset G, Fintype.card G ≤ 2*n^(sampleSize (2^k))*U.card ∧
      ∀ x ∈ U, ∀ y ∈ U, Quasi S v (smooth B F) k (x+y) := by
  have : Nonempty ↥B := hb.to_subtype
  have hh := good_half (F := sampled F B) (fun y i => hs _) (fun y i => hc _) k
  obtain ⟨U,z,hu,he⟩ := many_shifts hb hd hh
  refine ⟨U,hu,?_⟩
  intro x hx y hy a
  obtain ⟨s,h₁,h₂⟩ := he x hx
  obtain ⟨s',h₃,h₄⟩ := he y hy
  have hl := (abs_le.mp (shared_probe hs h₁ h₂ hn ht hp hv (a+x))).1
  have hr := (abs_le.mp (shared_probe hs h₃ h₄ hn ht hp hv (a+x))).2
  rw [add_assoc a,hG,add_zero] at hl
  rw [add_assoc a] at hr
  linarith only [hl,hr]

end LogRank.Periods
