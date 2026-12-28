import CycleFamily

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

namespace Renewal

open PowerSeries Block

variable {r m n d b N j : ℕ}

variable {e : ℕ}

def Ends (F : Modes r) (x : Profile r) (e n : ℕ) :=
  ∀ i : ℕ, e < i → i < r → read F x (n+i) = 0


/-- Compare prices at one index against the entire continuous family. -/
def slack {A : Type} (F : A → Modes r) (m e b N : ℕ)
    (x : A × Profile r) (i : Fin N) : Prop :=
  ∀ (z : A × Profile r) c, Pay (F z.1) m z.2 (b+i.val) c →
    Pay (F x.1) m x.2 (b+i.val) (c+e)

theorem test (F : Modes r) (hr : 2 ≤ r) (hm : r ≤ m) (x : Profile r) (n e : ℕ) :
    Pay F m x n (n+1+e) ↔ Ends F x e n := by
  refine ⟨fun h i hi hl => necessary F (by omega) h (by omega) (by omega),?_⟩
  intro h
  apply (realized F (by omega) _ _ _).mpr
  intro j hj
  rcases lt_or_ge j (m+1) with hj'|hj'
  · exact dvd_mul_of_dvd_right (initial F x hj') _
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj'
  rw [add_comm (m+1) i,shifted _ _ (by omega),← mul_assoc,← pow_add]
  rcases le_or_gt i (n+e) with h'|h'
  · exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  have h₁ := weights F m x i
  have hz : read F x i = 0 := by
    have hu := h (i-n) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (show n ≤ i by omega)] at hu
  rw [hz,show const 0 = 0 from map_zero _,sub_zero] at h₁
  obtain ⟨a,ha⟩ := h₁
  rw [ha,← mul_assoc,← pow_add]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

theorem slack_iff {A : Type} (F : A → Modes r) (hr : 2 ≤ r) (hm : r ≤ m)
    (x : A × Profile r) (i : Fin N) :
    slack F m e b N x i ↔ Ends (F x.1) x.2 e (b+i.val) := by
  rw [← test (F x.1) hr hm]
  constructor
  · intro h
    obtain ⟨⟨y,hy,_⟩,_⟩ := unique_price (F x.1) hr hm (b+i.val)
    exact h (x.1,y) _ hy
  exact fun h z c hc => more _ (by omega) h (Nat.add_le_add_right (least _ hr hm hc) _)

theorem leftward (F : Modes r) (x : Profile r) (h : Wins F x n)
    (h₁ : b ≤ n) (h₂ : n ≤ b+e) : Ends F x e b := by
  intro i hi hu
  have hz := h (b+i-n) (by omega) (by omega)
  rwa [Nat.add_sub_of_le (show n ≤ b+i by omega)] at hz

end Renewal
end SpectralMenu
end
