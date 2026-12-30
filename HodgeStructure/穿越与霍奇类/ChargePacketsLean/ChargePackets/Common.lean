import ChargePackets.Raw

namespace ChargePackets

variable {V B : Type}

def shared (task : V → V → Prop) (ok : V → V → Prop) : Prop :=
  ∀ x y, task x y → ok x y

theorem common_coverage [DecidableEq V] (task : V → V → Prop)
    (hne : ∀ x y, task x y → x ≠ y) (b : B → V → Prop) :
    shared task (fun x y => Raw b (atPoint x) (atPoint y))
      ↔ shared task (edge b) := by
  constructor
  · intro h x y hx
    exact (no_contraction b x y (hne x y hx)).mp (h x y hx)
  · intro h x y hx
    exact (no_contraction b x y (hne x y hx)).mpr (h x y hx)

theorem common_connected (task : V → V → Prop) (b : B → V → Prop) :
    shared task (fun x y => Span b (delta x y))
      ↔ shared task (Reach b) := by
  constructor
  · intro h x y hx
    exact (connected b x y).mp (h x y hx)
  · intro h x y hx
    exact (connected b x y).mpr (h x y hx)

theorem compare [DecidableEq V] (task : V → V → Prop)
    (hne : ∀ x y, task x y → x ≠ y) (b : B → V → Prop) :
    (shared task (fun x y => Span b (delta x y)) ∧
       ¬ shared task (fun x y => Raw b (atPoint x) (atPoint y))) ↔
     (shared task (Reach b) ∧ ¬ shared task (edge b)) := by
  rw [common_connected,common_coverage task hne b]

theorem hub (b : B → V → Prop) (a x y : V)
    (hx : edge b a x) (hy : edge b a y) : Span b (delta x y) :=
  telescoping (.chain (.flip (.step hx)) (.step hy))

def chainCost (allowed : B → V → Prop) (a : V) (v : List V) :=
    ∀ y ∈ v, a=y ∨ edge allowed a y

theorem chainCost_supplies (b : B → V → Prop) (a : V) (v : List V)
    (h : chainCost b a v) (x y : V) (hx : x ∈ v) (hy : y ∈ v) :
    Span b (delta x y) := by
  rcases h x hx with rfl | ux
  · rcases h y hy with rfl | uy
    · exact telescoping (.same _)
    · exact .take uy
  · rcases h y hy with rfl | uy
    · exact telescoping (.flip (.step ux))
    · exact hub b a x y ux uy

end ChargePackets
