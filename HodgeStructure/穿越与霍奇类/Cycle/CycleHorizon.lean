import CycleForever
import CycleProduct
import CycleCompress
import CycleSharp

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

namespace Renewal

open PowerSeries Block

variable {r m n d b N j : ℕ}

variable {J : Type} [Fintype J] {e : ℕ}

/-- Compare the actual price with all admissible spectra and all admissible weights. -/
def Accepts (F : Modes r) (x : Profile r) (m e n : ℕ) : Prop :=
  ∀ (G : Modes r) (y : Profile r) c, Pay G m y n c → Pay F m x n (c+e)

theorem accepted (F : Modes r) (x : Profile r) (hr : 2 ≤ r) (hm : r ≤ m) (n e : ℕ) :
    Accepts F x m e n ↔ Ends F x e n := by
  rw [← test F hr hm x n e]
  constructor
  · intro h
    obtain ⟨⟨y,hy,_⟩,_⟩ := unique_price F hr hm n
    exact h F y _ hy
  exact fun h G y c hy => more F (by omega) h (Nat.add_le_add_right (least G hr hm hy) _)

def Serves (F : J → Modes r) (x : J → Profile r) (m e n : ℕ) : Prop :=
  ∃ i, Accepts (F i) (x i) m e n

/-- A certificate for any given menu. The tested interval may start anywhere. -/
theorem horizon (F : J → Modes r) (x : J → Profile r) (hr : 2 ≤ r) (hm : r ≤ m)
    (he : e < r-1) (hN : (e+2)^Fintype.card J ≤ N)
    (h : ∀ n < N, Serves F x m e (b+n)) (t : ℕ) : Serves F x m e t := by
  by_contra hbad
  have ht (i : J) : ¬ Ends (F i) (x i) e t :=
    fun hi => hbad ⟨i,(accepted _ _ hr hm t e).mpr hi⟩
  choose a w ha hz hn using fun i => compress (F i) (x i) he t (ht i)
  have hv : ∀ n < N, (∏ j, ∑ i, w j i * (a j i)^(b+n)) = 0 := by
    intro n hl
    obtain ⟨j,hj⟩ := h n hl
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hz j _ ((accepted _ _ hr hm _ _).mp hj))
  exact (Finset.prod_ne_zero_iff.mpr (fun j _ => hn j)) (product_propagates a w ha hN hv t)

/-- The interval length is best possible for e = r-2, for every positive menu size. -/
theorem sharp (hr : 2 ≤ r) (hm : r ≤ m) (hj : 0 < j) :
    ∃ F : Fin j → Modes r, ∃ x : Fin j → Profile r,
      (∀ n < r^j-1, Serves F x m (r-2) n) ∧ ¬ Serves F x m (r-2) (r^j-1) := by
  obtain ⟨F,x,h⟩ := sharp_modes hr hj
  refine ⟨F,x,?_⟩
  simp only [Serves,accepted _ _ hr hm,h]
  have hp : 0 < r^j := pow_pos (by omega) _
  constructor
  · intro n hn hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  simpa only [Nat.sub_add_cancel hp,not_not] using (dvd_refl (r^j))

end Renewal
end SpectralMenu
end
