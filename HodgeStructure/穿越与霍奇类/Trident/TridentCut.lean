import TridentMissing
namespace Cross

variable {K B : Type*} [AddCommGroup K] [AddCommGroup B]
  {C : ℕ → Type*} [∀ i, Zero (C i)]

structure Cuts (L : Layers K B C) where
  a : K →+ K
  b : K →+ K
  c : K →+ K
  p : B →+ B
  q : B →+ B
  r : B →+ B
  pq : Function.Commute p q
  pr : Function.Commute p r
  qr : Function.Commute q r
  add : ℕ → K →+ B
  match_ch : ∀ i x, add i x = L.ch i x
  fa : ∀ i x, add i (a x) = p (add i x)
  fb : ∀ i x, add i (b x) = q (add i x)
  fc : ∀ i x, add i (c x) = r (add i x)

variable {L : Layers K B C} (D : Cuts L)
def take3 (x : K) := delta D.a D.b D.c x

theorem cut_ch (i : ℕ) (x : K) :
    L.ch i (take3 D x) = delta D.p D.q D.r (L.ch i x) := by
  rw [←D.match_ch, ←D.match_ch]
  exact delta_map _ _ _ _ _ _ _ (D.fa i) (D.fb i) (D.fc i) x

theorem cut_head (n : ℕ) (x : K)
    (free : ∀ i < n, Function.Injective (L.rat i))
    (low : ∀ i < n, missing D.p D.q D.r (L.ch i x)) :
    ∃ z : C n, L.rat n z = delta D.p D.q D.r (L.ch n x) := by
  rw [←cut_ch]
  apply integral_head L n (take3 D x) free
  intro i h
  rw [←D.match_ch]
  apply low_erase _ _ _ D.pq D.pr D.qr D.a D.b D.c (D.add i) (D.fa i) (D.fb i) (D.fc i) x
  rw [D.match_ch]
  exact low i h

end Cross
