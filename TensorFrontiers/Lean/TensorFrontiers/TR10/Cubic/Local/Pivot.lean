module

public import TensorFrontiers.TR10.Cubic.Local.Germs

/-! A pivot puts a finite family of coefficients over a common divisor and records leading terms. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Local


variable {R : Type} [CommRing R] {σ : Place R} {x y z a b : R}

@[simp] theorem Place.res_lift (σ : Place R) (v : ℂ) : σ.res (σ.lift v) = v :=
  σ.section_id v

theorem Place.res_of_unit (σ : Place R) (h : IsUnit x) : σ.res x ≠ 0 :=
  (h.map σ.res).ne_zero

/-- Divisibility by b with an infinitesimal coefficient. -/
def Tiny (σ : Place R) (b x : R) : Prop := ∃ r, σ.res r = 0 ∧ x = b * r

theorem Tiny.dvd (h : Tiny σ b x) : b ∣ x := by
  obtain ⟨r,_,hr⟩ := h
  exact ⟨r,hr⟩

theorem Tiny.zero (σ : Place R) (b : R) : Tiny σ b 0 :=
  ⟨0,map_zero _,(mul_zero _).symm⟩

theorem Tiny.add (h : Tiny σ b x) (g : Tiny σ b y) : Tiny σ b (x + y) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  exact ⟨u+v, by rw [map_add,hu,hv,add_zero], (mul_add _ _ _).symm⟩

theorem Tiny.sub (h : Tiny σ b x) (g : Tiny σ b y) : Tiny σ b (x - y) := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  exact ⟨u-v, by rw [map_sub,hu,hv,sub_zero], (mul_sub _ _ _).symm⟩

theorem Tiny.mul (h : Tiny σ b x) (z : R) : Tiny σ b (x * z) := by
  obtain ⟨u,hu,rfl⟩ := h
  exact ⟨u*z,by rw [map_mul,hu,zero_mul],mul_assoc _ _ _⟩

theorem Tiny.left (h : Tiny σ b x) (z : R) : Tiny σ b (z * x) := by
  rw [mul_comm]
  exact h.mul _

theorem Tiny.trans (h : Tiny σ b x) (ha : a ∣ b) : Tiny σ a x := by
  obtain ⟨u,hu,rfl⟩ := h
  obtain ⟨v,rfl⟩ := ha
  exact ⟨v*u,by rw [map_mul,hu,mul_zero],mul_assoc _ _ _⟩

theorem Tiny.of_mem (h : b ∣ x) (g : σ.res y = 0) : Tiny σ b (x*y) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u*y,by rw [map_mul,g,mul_zero],mul_assoc _ _ _⟩

theorem Tiny.sum {ι : Type} {s : Finset ι} {f : ι → R}
    (h : ∀ i ∈ s, Tiny σ b (f i)) : Tiny σ b (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Tiny.cancel [IsDomain R] (h : Tiny σ b (b * x)) (hb : b ≠ 0) : σ.res x = 0 := by
  obtain ⟨u,hu,he⟩ := h
  rwa [mul_left_cancel₀ hb he]

theorem Tiny.of_not_dvd (σ : Place R) (h : ¬ x ∣ b) : Tiny σ b x := by
  obtain ⟨t,rfl⟩ := (σ.comparable x b).resolve_left h
  refine ⟨t,?_,rfl⟩
  by_contra hn
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (σ.unit hn)
  exact h ⟨u,by rw [mul_assoc,hu,mul_one]⟩

theorem Tiny.strict [IsDomain R] (h : Tiny σ b x) (hb : b ≠ 0) : ¬ x ∣ b := by
  rintro ⟨u,hu⟩
  have he := h.mul u
  rw [← hu] at he
  have h0 := (show Tiny σ b (b * 1) from by simpa using he).cancel hb
  simp at h0

theorem dominant (σ : Place R) {ι : Type} (v : ι → R) (s : Finset ι) (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, v i ∣ v j := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with he|hne
    · exact ⟨i,Finset.mem_insert_self ..,by simp [he]⟩
    obtain ⟨j,hj,h⟩ := ih hne
    rcases σ.comparable (v i) (v j) with ha|ha
    · refine ⟨i,Finset.mem_insert_self ..,?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact dvd_rfl
      exact ha.trans (h _ hk)
    refine ⟨j,Finset.mem_insert_of_mem hj,?_⟩
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · exact ha
    exact h k hk

variable {κ : Type} [Fintype κ]

theorem leading [IsDomain R] (σ : Place R) (z : κ → R) (θ b : R) :
    (∀ i, θ ∣ b * z i) ∨
    ∃ (r : R) (u : κ → R), z = r • u ∧ ¬ θ ∣ b * r ∧ (σ.res ∘ u) ≠ 0 := by
  by_cases hz : ∀ i, θ ∣ b * z i
  · exact Or.inl hz
  right
  obtain ⟨i,hi⟩ := not_forall.mp hz
  obtain ⟨j,_,hj⟩ := dominant σ z Finset.univ ⟨i,Finset.mem_univ i⟩
  choose u hu using (fun k => hj k (Finset.mem_univ k))
  have he : ¬ θ ∣ b * z j := by
    intro h
    apply hi
    rw [hu i, ← mul_assoc]
    exact dvd_mul_of_dvd_left h _
  have hn : z j ≠ 0 := by
    intro h
    exact he (by rw [h,mul_zero];exact dvd_zero _)
  refine ⟨z j,u,funext hu,he,?_⟩
  intro hh
  have h1 : u j = 1 := mul_left_cancel₀ hn ((hu j).symm.trans (mul_one _).symm)
  have h2 : σ.res (u j) = 0 := congrFun hh j
  simp [h1] at h2

theorem place_zero (σ : Place R) {θ b x : R} (h : ¬ θ ∣ b)
    (g : θ ∣ b * x) : σ.res x = 0 := by
  by_contra hx
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp (σ.unit hx)
  exact h (by simpa [mul_assoc,hy] using dvd_mul_of_dvd_left g y)

end TensorFrontiers.TR10.Cubic.Local
