import OddDelta

noncomputable section
namespace OddCube
variable {V W : Type}

def prism (F G : V → W) (f : Co W) : Co V
  | [] => false
  | a :: l => f (F a :: G a :: l.map G) ^^ prism F G (front (F a) f) l

theorem prism_mix (F G : V → W) (f g : Co W) (l : List V) :
    prism F G (mix f g) l = (prism F G f l ^^ prism F G g l) := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    change ((f (F a :: G a :: l.map G) ^^ g (F a :: G a :: l.map G)) ^^
      prism F G (mix (front (F a) f) (front (F a) g)) l) = _
    rw [ih,prism,prism]
    exact (show ∀ x y z t : Bool, ((x ^^ y) ^^ (z ^^ t)) = ((x ^^ z) ^^ (y ^^ t))
      by decide) _ _ _ _

theorem prism_identity (F G : V → W) (f : Co W) (l : List V) :
    (delta (prism F G f) l ^^ prism F G (delta f) l) =
      (f (l.map F) ^^ f (l.map G)) := by
  induction l generalizing f with
  | nil => simp [delta,prism]
  | cons a l ih =>
    have h : front a (prism F G f) =
        mix (pull G (front (G a) (front (F a) f))) (prism F G (front (F a) f)) := rfl
    have e : front (F a) (delta f) = mix f (delta (front (F a) f)) := by rfl
    rw [delta,h,delta_mix,delta_pull,prism,delta,delta,e,prism_mix]
    have r := ih (front (F a) f)
    rw [List.map_cons,List.map_cons]
    exact (show ∀ p z c y x e v : Bool, (c ^^ e) = (v ^^ x) →
        ((p ^^ (z ^^ c)) ^^ ((y ^^ (x ^^ z)) ^^ (p ^^ e))) = (v ^^ y)
      by decide) _ _ _ _ _ _ _ r

theorem prism_zero (F G : V → W) {f : Co W} {l : List V}
    (h : ∀ r : List W, (∀ y ∈ r, ∃ x ∈ l, y = F x ∨ y = G x) → f r = false) :
    prism F G f l = false := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    have h1 : f (F a :: G a :: l.map G) = false := by
      apply h
      intro y hy
      simp only [List.mem_cons, List.mem_map] at hy
      rcases hy with rfl|rfl|⟨x,hx,rfl⟩
      · exact ⟨a,by simp,.inl rfl⟩
      · exact ⟨a,by simp,.inr rfl⟩
      · exact ⟨x,List.mem_cons_of_mem _ hx,.inr rfl⟩
    rw [prism,h1,Bool.false_xor]
    apply ih
    intro r hr
    apply h
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨a,by simp,.inl rfl⟩
    obtain ⟨x,hx,he⟩ := hr y hy
    exact ⟨x,List.mem_cons_of_mem _ hx,he⟩

end OddCube
