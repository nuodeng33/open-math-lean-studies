import OddPrism

noncomputable section
namespace OddCube
variable {V W : Type}

def Near (D B : List V → Prop) (F G : V → V) : Prop :=
  ∀ (l : List V), D l → ∀ r : List V,
    (∀ y ∈ r, ∃ x ∈ l, y = F x ∨ y = G x) → B r

def Slide (D : List V → Prop) (f : Co V) (F G : V → V) : Prop :=
  ∃ p : Co V, ∀ l, D l → delta p l = (f (l.map F) ^^ f (l.map G))

theorem slideStep {D B : List V → Prop} {f : Co V} {F G : V → V}
    (hc : ∀ l, B l → delta f l = false) (h : Near D B F G) : Slide D f F G := by
  refine ⟨prism F G f, fun l hl => ?_⟩
  have hz := prism_zero F G (f:=delta f) (l:=l) fun r hr => hc r (h l hl r hr)
  have t := prism_identity F G f l
  rwa [hz,Bool.xor_false] at t

theorem slideTrans {D : List V → Prop} {f : Co V} {F G H : V → V}
    (u : Slide D f F G) (v : Slide D f G H) : Slide D f F H := by
  obtain ⟨p,hp⟩ := u
  obtain ⟨q,hq⟩ := v
  refine ⟨mix p q,fun l hl => ?_⟩
  rw [delta_mix,hp _ hl,hq _ hl,Bool.xor_assoc,cancellation]

theorem slideSeq {D B : List V → Prop} {f : Co V}
    (hc : ∀ l, B l → delta f l = false) (H : ℕ → V → V) (n : ℕ)
    (h : ∀ i, i<n → Near D B (H i) (H (i+1))) : Slide D f (H 0) (H n) := by
  induction n with
  | zero =>
    refine ⟨delta (fun _ => false),fun l _ => ?_⟩
    rw [Bool.xor_self,twice]
  | succ n ih =>
    exact slideTrans (ih fun i hi => h i (by omega)) (slideStep hc (h n (by omega)))

def Settles (D B : List V → Prop) (f : Co V) : Prop :=
  (∀ l, B l → delta f l = false) → ∃ a : V, Slide D f id (fun _ => a)

inductive Roof (A : V → V) (B : List V → Prop) : ℕ → Co V → Prop
  | zero (f : Co V) (h : ∀ x, B [x] → turn A f [x] = true) : Roof A B 0 f
  | succ {k : ℕ} {f : Co V} (g : Co V) (hr : Roof A B k f)
      (h : ∀ l, B l → turn A g l = delta f l) : Roof A B (k+1) g

theorem slideKill {D : List V → Prop} {f : Co V} {A : V → V} {a : V}
    (hd : ∀ l, D l → D (l.map A)) (h : Slide D f id (fun _ => a)) :
    ∃ p : Co V, ∀ l, D l → delta (turn A p) l = turn A f l := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p, fun l hl => ?_⟩
  rw [commute]
  unfold turn mix pull
  rw [hp _ hl,hp _ (hd l hl), List.map_id, List.map_id, List.map_map]
  have e : ((fun _ : V => a) ∘ A) = (fun _ : V => a) := rfl
  rw [e]
  exact (show ∀ x y z : Bool, ((x ^^ z) ^^ (y ^^ z)) = (x ^^ y) by decide) _ _ _

end OddCube
