import KSFinalRnMenu

namespace KSFinal
noncomputable section
namespace Rounding
open SurfaceBridge Helly Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

open SpectralMenu

def Rounds (a : ℕ) (ε : ℝ) := ∀ {N : ℕ} (S : Fin N→Word) (n : Fin N→ℕ),
    (∀ i, Best a (S i) (n i)) → ∀ j : ℕ,
      Covers (accepts a S n ε) j ↔ Covers (accepts a S n 0) j

theorem one_cover {N : ℕ} {B : Type} (P : B→Fin N→Prop) :
    Covers P 1 ↔ ∃ b, ∀ i,P b i := by
  constructor
  · rintro ⟨T,hT,hc,h⟩
    have he : T.card=1 := le_antisymm hc (Finset.card_pos.mpr hT)
    obtain ⟨b,rfl⟩ := Finset.card_eq_one.mp he
    refine ⟨b,?_⟩
    intro i
    obtain ⟨b',hb',hi⟩ := h i
    rwa [Finset.mem_singleton.mp hb'] at hi
  rintro ⟨b,h⟩
  exact ⟨{b},Finset.singleton_nonempty _,by simp,fun i => ⟨b,Finset.mem_singleton_self _,h i⟩⟩

theorem critical (r : ℕ) (ε : ℝ) (hn : 0≤ε) :
    Rounds (r+2) ε ↔ ε<1/((r:ℝ)+2) := by
  constructor
  · intro h
    obtain ⟨W,hW⟩ := team_exists r
    have hs := h W (fun _ => 1) hW.individual 1
    rw [one_cover,one_cover] at hs
    change (∃ p : Price (r+2), ∀ i,close p ε (W i) 1) ↔
        (∃ p : Price (r+2), ∀ i,close p 0 (W i) 1) at hs
    rw [threshold_single hW,threshold_single hW] at hs
    exact lt_of_not_ge fun he => (not_le.mpr (by positivity)) (hs.mp he)
  intro h
  have he : ((max 2 (r+2):ℕ):ℝ)*ε<1 := by
    rw [max_eq_right (show 2≤r+2 by omega),Nat.cast_add,Nat.cast_ofNat,mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp h
  intro N S n hb j
  exact covers_same hb he hn

theorem coexist (r : ℕ) :
    ∃ W : Tag r→Word,
      (∀ i,(W i).card=4 ∧ (∀ x∈W i, live (r+2) x) ∧ allSigns (r+2) (W i) ∧
        Best (r+2) (W i) 1) ∧
      (∀ ε : ℝ, (∃ p : Price (r+2), ∀ i, close p ε (W i) 1) ↔ 1/((r:ℝ)+2)≤ε) ∧
      (∀ i j : Tag r,i≠j → ∀ ε : ℝ,
        (∃ p,OK (Build (r+2)) W ε p i ∧ OK (Build (r+2)) W ε p j) ↔ 1/2≤ε) ∧
      (∀ ε : ℝ, ∀ j : ℕ, 0<j → Intrinsic (OK (Build (r+2)) W ε) j
        (if threshold (r+2) j ε then 0 else 1)) := by
  obtain ⟨W,h⟩ := team_exists r
  exact ⟨W,fun i => ⟨(h i).1,(h.one i).live_all,made_signs (h.one i).makes,h.individual i⟩,
    threshold_single h,(shorter_data h).half,
    fun ε _ hj => ((shorter_data h).robust ε hj).1⟩

end Rounding
end
end KSFinal
