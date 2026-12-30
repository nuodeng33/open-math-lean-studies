import HeptBranch

namespace Heptad
open Polynomial
noncomputable section

def signal (a b c : P) := F ∣ code fst*a + code snd*b + code trd*c

theorem reduce_signal (a b c : P) : signal a b c ↔ ok a b c := by
  rw [signal,actual.1,actual.2.1,actual.2.2,ok]

theorem read_one {a b c d e f i j k : ℤ}
    (ha : one a) (hb : one b) (hc : one c)
    (hd : one d) (he : one e) (hf : one f)
    (hi : one i) (hj : one j) (hk : one k) :
    signal (triple a b c) (triple d e f) (triple i j k) ↔
      a=i ∧ b=j ∧ c=k ∧ d=i ∧ e=j ∧ f=k := by
  rw [reduce_signal]
  exact one_copy ha hb hc hd he hf hi hj hk

theorem genuine (a b c : P) :
    compose a b c ↔ signal a b c ∧ (3:ℤ) ∣ c.eval (-1) := by
  rw [reduce_signal]
  exact compose_exact a b c

theorem heptad :
    (profile fst 8 (-6) (-2) ∧ profile snd (-4) 8 (-6) ∧ profile trd (-4) (-2) 8) ∧
    (∀ a b c : P, compose a b c ↔ signal a b c ∧ (3:ℤ) ∣ c.eval (-1)) ∧
    (∀ n : ℤ, signal (C n) (C n) (C n) ∧
      (compose (C n) (C n) (C n) ↔ (3:ℤ) ∣ n)) ∧
    (signal 1 1 1 ∧ ¬ compose 1 1 1) := by
  have h1 := (reduce_signal 1 1 1).mpr (diagonal _)
  refine ⟨packets.2,genuine,fun n =>
    ⟨(reduce_signal _ _ _).mpr (diagonal _),triple_cost n⟩,h1,?_⟩
  intro ht
  have h0 := ((genuine _ _ _).mp ht).2
  norm_num at h0

end
end Heptad
