import EdgeCodeDimension

namespace EdgeCode

theorem volume_graph (r : ℕ) [NeZero r] (ho : Odd r) :
    ∃ f : ZMod r → ZMod r, Function.Involutive f ∧ (∀ i, f i = i ↔ i = 0) ∧
    let E := edges r f
    (∀ m u, single E 0 21 m u ↔ 21+r ≤ m ∧ 3*(21+r) ≤ 2*u ∧ 2*u+3*(21+r) ≤ 6*m) ∧
    (∀ a b u, mixed E 0 21 a b u ↔ 21 ≤ a ∧ r ≤ b ∧
        3*(21+r) ≤ 2*u ∧ 2*u+3*(21+r) ≤ 6*(a+b)) ∧
    (∀ s c, target E 0 21 s c → s + cost c ≤ 21+r → s = 21 ∧ c = (fun _ => 1)) ∧
    (∀ m, (∃ n, boundary E 0 n 1 ∧ cost n ≤ m) ↔ r ≤ m) := by
  obtain ⟨f,hf,hn,he⟩ := distinguished r ho
  have h : Odd 21 := ⟨10, rfl⟩
  have hv : Odd (Fintype.card (ZMod r)) := by rwa [ZMod.card]
  refine ⟨f,hf,hn,?_,?_,?_,?_⟩
  · simpa only [ZMod.card] using single_window he h hv
  · simpa only [ZMod.card] using mixed_window he h hv
  · intro s c ht hm
    exact exact_first he ht (by rwa [ZMod.card])
  · simpa only [ZMod.card] using exposed he (show Odd 1 from ⟨0,rfl⟩)

theorem first_window (l : ℕ) (hl : 24 ≤ l) (he : Even l) :
    ∃ (r : ℕ) (_ : NeZero r) (f : ZMod r → ZMod r),
      r = l - 21 ∧
      (∀ m u, single (edges r f) 0 21 m u ↔ l ≤ m ∧ 3*l ≤ 2*u ∧ 2*u+3*l ≤ 6*m) ∧
      (∀ u, single (edges r f) 0 21 l u ↔ u = 3 * l / 2) := by
  let r := l - 21
  have hr : 21+r = l := by unfold r; omega
  have hz : NeZero r := ⟨by omega⟩
  obtain ⟨k, hk⟩ := he
  have ho : Odd r := ⟨k - 11, by omega⟩
  obtain ⟨f,_,_,hs,_⟩ := volume_graph r ho
  rw [hr] at hs
  refine ⟨r,hz,f,rfl,hs,?_⟩
  intro u
  rw [hs]
  omega

end EdgeCode
