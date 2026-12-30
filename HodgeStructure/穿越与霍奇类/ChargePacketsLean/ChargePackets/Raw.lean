import ChargePackets.Path
namespace ChargePackets
variable {V B : Type}

inductive Raw (b : B → V → Prop) : (V → Nat) → (V → Nat) → Prop
  | unit : Raw b (fun _ => 0) (fun _ => 0)
  | pairs (u : V → Nat) : Raw b u u
  | block {P N : V → Nat} (i : B) (pos : ∀ v, 0 < P v → b i v)
      (neg : ∀ v, 0 < N v → b i v) (balanced : ∀ v, 0 < P v → ∃ w, 0 < N w) :
      Raw b P N
  | prod {P N Q M} (h : Raw b P N) (k : Raw b Q M) :
      Raw b (fun i => P i + Q i) (fun i => N i + M i)

theorem raw_support {b : B → V → Prop} {P N : V → Nat} (r : Raw b P N) (x : V)
    (h : 0 < P x) : ∃ y, 0 < N y ∧ (x=y ∨ edge b x y) := by
  induction r with
  | unit => exact False.elim (Nat.not_lt_zero _ h)
  | pairs u => exact ⟨x, h, .inl rfl⟩
  | block i pos neg bal =>
    obtain ⟨y,k⟩ := bal x h
    exact ⟨y,k,.inr ⟨i,pos x h,neg y k⟩⟩
  | @prod P N Q M _ _ ih it =>
    change 0 < P x + Q x at h
    by_cases k : 0 < P x
    · obtain ⟨y,hy,ht⟩ := ih k
      exact ⟨y, by change 0 < N y + M y; omega,ht⟩
    · obtain ⟨y,hy,ht⟩ := it (by omega)
      exact ⟨y, by change 0 < N y + M y; omega,ht⟩

def atPoint [DecidableEq V] (x i : V) : Nat := if x=i then 1 else 0

theorem raw_to_edge [DecidableEq V] {b : B → V → Prop} {x y : V}
    (hne : x ≠ y) (r : Raw b (atPoint x) (atPoint y)) : edge b x y := by
  obtain ⟨z,hz,ht⟩ := raw_support r x (by simp [atPoint])
  have hy : y=z := by unfold atPoint at hz; split at hz <;> grind
  rw [← hy] at ht
  exact ht.resolve_left hne

theorem edge_to_raw [DecidableEq V] {b : B → V → Prop} {x y : V}
    (h : edge b x y) : Raw b (atPoint x) (atPoint y) := by
  obtain ⟨i,p,q⟩ := h
  apply Raw.block i
  · intro w hw
    by_cases e : x=w
    · rw [← e]; exact p
    · simp [atPoint,e] at hw
  · intro w hw
    by_cases e : y=w
    · rw [← e]; exact q
    · simp [atPoint,e] at hw
  · intro _ _
    exact ⟨y,by simp [atPoint]⟩

theorem no_contraction [DecidableEq V] (b : B → V → Prop)
    (x y : V) (hne : x ≠ y) :
    Raw b (atPoint x) (atPoint y) ↔ edge b x y :=
  ⟨raw_to_edge hne,edge_to_raw⟩

theorem contrast [DecidableEq V] (b : B → V → Prop)
    (x y : V) (hne : x ≠ y) :
    (Span b (delta x y) ∧ ¬Raw b (atPoint x) (atPoint y))
      ↔ (Reach b x y ∧ ¬edge b x y) := by
  rw [connected,no_contraction b x y hne]

end ChargePackets
