import PrymEuler
namespace PrymBlow
open PrymEuler

theorem positiveCount (l : List Nat) (ok : ∀ m ∈ l, 0 < m) :
    l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons m l ih =>
    have hm := ok m (by simp)
    have he := ih (by intro x hx; exact ok _ (by simp [hx]))
    simp only [List.length_cons,List.sum_cons]
    omega

theorem twoSections (l : List Nat) (ok : ∀ m ∈ l, 0 < m)
    (hx : l.length = 2) (hs : l.sum ≤ 2) : l = [1,1] := by
  match l with
  | [] => simp at hx
  | [_] => simp at hx
  | [i,j] =>
    have hi := ok i (by simp)
    have hj := ok j (by simp)
    simp only [List.sum_cons,List.sum_nil] at hs
    rw [show i=1 by omega,show j=1 by omega]
  | _ :: _ :: _ :: _ => simp at hx

theorem sharp (d e f z δ c p : Nat) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hz : z+4 = cost d + cost e + cost f + 10 + 2 + δ)
    (l : List Nat) (ok : ∀ m ∈ l, 0 < m)
    (noether : c+z = 24+l.length) (adjunction : p+l.sum = 2) :
    z = 26 ∧ c = 0 ∧ p = 0 ∧ l = [1,1] ∧ d = 1 ∧ e = 1 ∧ f = 1 ∧ δ = 0 := by
  have hlow := lower d e f z δ hd he hf hz
  have hcnt := positiveCount l ok
  have hhigh : z ≤ 26 := by omega
  exact ⟨by omega, by omega, by omega, twoSections _ ok (by omega) (by omega),
    forcedOrders d e f z δ hd he hf hz hhigh⟩

end PrymBlow