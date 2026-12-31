import JetBandRead

namespace JetBand

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {F : Layers A} {G : Layers B} {H : Layers C}
variable {D : Step F G} {E : Step G H} {m p : ℕ} {Z : Type*} [AddCommGroup Z]

def Full (E : Step G H) (L : Reading D p Z) (m : ℕ) (z : ℕ → B) (y : Z) : Prop :=
  ∃ x ∈ band G (order m p), diff E x = 0 ∧
     (∃ u ∈ band F (order 1 p), z - diff D u = x) ∧ read L x = y

def Segment (E : Step G H) (L : Reading D p Z) (m : ℕ) (z : ℕ → B) (y : Z) : Prop :=
  ∃ t ∈ band G (tail m p), diff E t ∈ band H (line m p) ∧
    Match D m p z t ∧ read L t = y

theorem extract (R : Rows D E) (hm : 2 ≤ m) (hp : 2 ≤ p)
    (L : Reading D p Z) {z y} (q : Full E L m z y) : Segment E L m z y := by
  obtain ⟨x,hx,he,⟨u,hu,h⟩,hr⟩ := q
  obtain ⟨v,hv,hh⟩ := to_tail R hm hp hx he
  refine ⟨_,hh,?_,?_,?_⟩
  · rw [map_sub,he,R.sq,sub_zero]
    exact (band H _).zero_mem
  · exact direct_match hm hp (E := E)
      ⟨x,hx,he,⟨u,hu,h⟩,v,hv,by rw [sub_self]; exact (band G _).zero_mem⟩
  · rw [map_sub,read_diff L hm hp hv,sub_zero,hr]

theorem restore (R : Rows D E) (hm : 2 ≤ m) (hp : 2 ≤ p)
    (L : Reading D p Z) {z y} (hz : diff E z = 0) (q : Segment E L m z y) :
    Full E L m z y := by
  obtain ⟨t,ht,_,h,r⟩ := q
  obtain ⟨x,hx,he,h1,v,hv,h2⟩ := (simultaneous R hm hp z t hz ht).mpr h
  exact ⟨x,hx,he,h1,(read_agree L hm hp hv h2).trans r⟩

theorem image_iff (R : Rows D E) (hm : 2 ≤ m) (hp : 2 ≤ p)
    (L : Reading D p Z) {z} (hz : diff E z = 0) (y : Z) :
    Full E L m z y ↔ Segment E L m z y :=
  ⟨extract R hm hp L, restore R hm hp L hz⟩

theorem relative_iff (R : Rows D E) (hm : 2 ≤ m) (hp : 2 ≤ p)
    (L : Reading D p Z) (y : Z) :
    Full E L m 0 y ↔ Segment E L m 0 y :=
  image_iff R hm hp L (map_zero _) y

theorem families_iff (R : Rows D E) (hm : 2 ≤ m) (hp : 2 ≤ p)
    (L : Reading D p Z) (S : Set (ℕ → B)) (closed : ∀ z ∈ S, diff E z = 0) (y : Z) :
    (∃ z ∈ S, Full E L m z y) ↔ ∃ z ∈ S, Segment E L m z y := by
  constructor
  · rintro ⟨z,hz,h⟩
    exact ⟨z,hz,(image_iff R hm hp L (closed _ hz) y).mp h⟩
  · rintro ⟨z,hz,h⟩
    exact ⟨z,hz,(image_iff R hm hp L (closed _ hz) y).mpr h⟩

end JetBand
