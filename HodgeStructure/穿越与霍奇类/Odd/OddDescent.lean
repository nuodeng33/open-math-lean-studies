import OddSlide

noncomputable section
namespace OddCube
variable {V W : Type}

theorem turn_mix (A : V → V) (f g : Co V) (l : List V) :
    turn A (mix f g) l = (turn A f l ^^ turn A g l) := by
  unfold turn mix pull
  exact (show ∀ x y z t : Bool, ((x ^^ y) ^^ (z ^^ t)) = ((x ^^ z) ^^ (y ^^ t))
    by decide) _ _ _ _

theorem adjust {A : V → V} {B : List V → Prop} {n : ℕ} {f : Co V}
    (ha : Function.Involutive A) (hr : Roof A B n f) (p : Co V) :
    Roof A B n (mix f (turn A p)) := by
  cases hr with
  | zero f h =>
    exact .zero _ fun x hx => by rw [turn_mix, turn_turn ha, Bool.xor_false, h _ hx]
  | succ f hr h =>
    exact .succ _ hr fun l hl => by rw [turn_mix, turn_turn ha, Bool.xor_false, h _ hl]

theorem obstruct {A : V → V} {B : List V → Prop} {n : ℕ} {f : Co V}
    (ha : Function.Involutive A) (hr : Roof A B n f)
    (D : ℕ → List V → Prop) (x : V) (hx : D 0 [x])
    (hd : ∀ i, i ≤ n → ∀ l, D i l → D i (l.map A))
    (hb : ∀ i, i ≤ n → ∀ l, D i l → B l)
    (hs : ∀ i, i ≤ n → ∀ g, Settles (D i) (D (i+1)) g)
    (hc : ∀ l, D (n+1) l → delta f l = false) : False := by
  induction n generalizing f with
  | zero =>
    obtain ⟨a,hs'⟩ := hs 0 le_rfl f hc
    obtain ⟨p,hp⟩ := slideKill (hd 0 le_rfl) hs'
    have h := hp _ hx
    cases hr with
    | zero f hz =>
      rw [hz _ (hb 0 le_rfl _ hx)] at h
      simp [turn,delta,mix,pull] at h
  | succ n ih =>
    obtain ⟨a,hs'⟩ := hs (n+1) le_rfl f hc
    obtain ⟨p,hp⟩ := slideKill (hd (n+1) le_rfl) hs'
    cases hr with
    | succ f h' ht =>
      apply ih (adjust ha h' p) (fun i h => hd i (by omega))
        (fun i h => hb i (by omega)) (fun i h => hs i (by omega))
      intro l hl
      rw [delta_mix,hp l hl,ht _ (hb _ le_rfl _ hl),Bool.xor_self]

end OddCube
