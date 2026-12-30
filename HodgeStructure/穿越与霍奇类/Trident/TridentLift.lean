import TridentProduct
namespace Cross
variable {K B : Type*} [AddCommGroup K] [CommRing B]
  {C : ℕ → Type*} [∀ i, Zero (C i)]
  {L : Layers K B C} (D : Cuts L)

def anchored (x : K) := step D.a (step D.b x)

theorem anchored_ch (i : ℕ) (x : K) :
    L.ch i (anchored D x) = step D.p (step D.q (L.ch i x)) := by
  rw [← D.match_ch, ← D.match_ch]
  simp only [anchored,step,map_sub,D.fa,D.fb]

theorem anchored_delta (i : ℕ) (x : K) :
    L.ch i (take3 D x) = step D.r (L.ch i (anchored D x)) := by
  rw [cut_ch, anchored_ch, delta, step_comm D.q D.r D.qr, step_comm D.p D.r D.pr]

theorem anchored_integral (x : K)
    (free : ∀ i < 3, Function.Injective (L.rat i))
    (T : ProductData D.r (fun i => L.ch i (anchored D x))) :
    ∃ z : C 3, L.rat 3 z = delta D.p D.q D.r (L.ch 3 x) := by
  rw [←cut_ch]
  apply integral_head L 3 _ free
  intro i h
  rw [anchored_delta]
  apply step_fixed
  exact grade_fixed T i h

end Cross
