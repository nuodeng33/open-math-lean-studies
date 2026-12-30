/-! Integer endpoint differences in an arbitrary family of source blocks. -/
namespace ChargePackets
variable {V B : Type}

def edge (b : B → V → Prop) (x y : V) : Prop := ∃ i, b i x ∧ b i y

inductive Reach (b : B → V → Prop) : V → V → Prop
  | same (x) : Reach b x x
  | step {x y} (h : edge b x y) : Reach b x y
  | flip {x y} (h : Reach b x y) : Reach b y x
  | chain {x y z} (h : Reach b x y) (k : Reach b y z) : Reach b x z

def delta (x y : V) (f : V → Int) : Int := f x - f y

inductive Span (b : B → V → Prop) : ((V → Int) → Int) → Prop
  | zero : Span b (fun _ => 0)
  | take {x y} (h : edge b x y) : Span b (delta x y)
  | neg {r} (h : Span b r) : Span b (fun f => -r f)
  | add {r s} (h : Span b r) (k : Span b s) : Span b (fun f => r f + s f)

theorem cut {b : B → V → Prop} {q : (V → Int) → Int} (h : Span b q)
    (f : V → Int) (hc : ∀ x y, edge b x y → f x=f y) : q f = 0 := by
  induction h with
  | zero => rfl
  | take h =>
    unfold delta
    rw [hc _ _ h]
    omega
  | neg _ ih => simp [ih]
  | add _ _ ih it => simp [ih,it]

theorem telescoping {b : B → V → Prop} {x y : V} (h : Reach b x y) :
    Span b (delta x y) := by
  induction h with
  | same x =>
    have e : delta x x=(fun _ => 0) := by funext f; unfold delta; omega
    rw [e]
    exact .zero
  | step h => exact .take h
  | @flip x y _ ih =>
    have e : delta y x=(fun f => -delta x y f) := by funext f; unfold delta; omega
    rw [e]
    exact .neg ih
  | @chain x y z _ _ ih it =>
    have e : delta x z=(fun f => delta x y f + delta y z f) := by
      funext f
      unfold delta
      omega
    rw [e]
    exact .add ih it

theorem separated {b : B → V → Prop} {x y : V} (h : Span b (delta x y)) :
    Reach b x y := by
  classical
  let c := fun z => if Reach b x z then (1:Int) else 0
  have hc : ∀ u v, edge b u v → c u = c v := by
    intro u v k
    have e : Reach b x u ↔ Reach b x v :=
      ⟨fun a => .chain a (.step k),fun a => .chain a (.flip (.step k))⟩
    simp only [c,e]
  have h0 := cut h c hc
  have hx : Reach b x x := .same x
  by_cases hy : Reach b x y
  · exact hy
  · simp [delta,c,hx,hy] at h0

theorem connected (b : B → V → Prop) (x y : V) :
    Span b (delta x y) ↔ Reach b x y :=
  ⟨separated, telescoping⟩

end ChargePackets
