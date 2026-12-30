/-! A sign comparison for shared derived factors, after orientation. -/
namespace QuarticSpecial

def unitSign (x : Int) := x=1 ∨ x= -1

theorem match_signature (u v d : Int)
    (e : 2*(d-u)=2*(d-v)) :
    2*u-d=2*v-d := by omega

theorem match_active (u v c : Int) (hu : unitSign u)
    (hv : unitSign v) (hc : unitSign c) (e : c+u=0 ↔ c+v=0) :
    u=v := by
  unfold unitSign at *
  omega

variable {I : Type}

theorem full_profile (u v c : I → Int) (hu : ∀ i, unitSign (u i))
    (hv : ∀ i, unitSign (v i)) (hc : ∀ i, unitSign (c i))
    (e : ∀ i, c i+u i=0 ↔ c i+v i=0) :
    u=v := by
  funext i
  exact match_active (u i) (v i) (c i) (hu i) (hv i) (hc i) (e i)

theorem no_constant_match (u c : I → Int)
    (hc : ∀ i, unitSign (c i)) (h : ∃ i,c i=u i) :
    ¬ ∀ i,c i+u i=0 := by
  obtain ⟨i,t⟩ := h
  intro h0
  have hu := hc i
  have hz := h0 i
  unfold unitSign at hu
  omega

theorem profile_or_dual (u v c : I → Int) (hu : ∀ i, unitSign (u i))
    (hv : ∀ i, unitSign (v i)) (hc : ∀ i, unitSign (c i))
    (e : ∀ i, c i+u i=0 ↔ c i+v i=0)
    (a b : Int) (ha : unitSign a) (hb : unitSign b) :
    (∀ i, a*(c i+u i)=b*(c i+v i)) ∨
    (∀ i, a*(c i+u i)= -(b*(c i+v i))) := by
  have h := full_profile u v c hu hv hc e
  subst v
  have he : a=b ∨ a= -b := by unfold unitSign at *;omega
  rcases he with he|he
  · exact Or.inl (fun _ => by rw [he])
  · exact Or.inr (fun _ => by rw [he];grind)

theorem inert (u v : Int)
    (hv : 0≤v ∧ v≤1) (h : u+v=2) :
    (u=2 ∧ v=0) ∨ (u=1 ∧ v=1) := by omega

theorem two_places (x y u v : Int)
    (hu : 0≤u ∧ u≤1) (hv : 0≤v ∧ v≤1)
    (h₁ : x+u=2) (h₂ : y+v=2) :
    (x=2 ∧ y=2) ∨ (x=1 ∧ y=1) ∨
    (x=2 ∧ y=1 ∧ u=0 ∧ v=1) ∨
    (x=1 ∧ y=2 ∧ u=1 ∧ v=0) := by
  have h0 := inert x u hu h₁
  have h3 := inert y v hv h₂
  omega

end QuarticSpecial
