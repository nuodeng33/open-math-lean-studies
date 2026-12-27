module

public import LogRank.TiltPivot

/-!
A product identity modulo independent spaces on two sides lets
one recover the square of a coordinate across a pivot.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Module Submodule Filter Topology

variable {X Y : Type} [Fintype X] [Fintype Y] {A L P V : Space X} {B : Space Y}
    {u : X → ℝ} {v : Y → ℝ} {D : Y → X → ℝ}

theorem positive_inc (hu : u ∉ A) : 0 < inc A (family (fun _ : Unit => u)) := by
  unfold inc
  apply Nat.sub_pos_of_lt
  apply Submodule.finrank_strictMono
  refine lt_of_le_not_ge le_sup_left fun h => hu (h ?_)
  exact (le_sup_right : family (fun _ : Unit => u) ≤ _)
    (subset_span (Set.mem_range_self ()))

theorem recover_right (hu : u ∉ A) (L R : X → Y → ℝ)
    (hl : ∀ y, (fun x => L x y) ∈ A) (hr : ∀ x, R x ∈ B)
    (h : ∀ x y, u x * v y = L x y + R x y) : v ∈ B := by
  by_contra hn
  have hh := rank_mod (fun _ : Unit => u) (fun _ => v) A B L R hl hr
    (by intro x y; simpa using h x y)
  rw [Fintype.card_unit] at hh
  have hx := positive_inc hu
  have hy := positive_inc hn
  omega

def SquareLaw (L : Space X) (B : Space Y) (D : Y → X → ℝ) : Prop :=
  ∃ l r : X → Y → ℝ, (∀ y, (fun x => l x y) ∈ L) ∧
    (∀ x, r x ∈ B) ∧ ∀ x y, D y x ^ 2 = l x y + r x y

theorem SquareLaw.coefficient (h : SquareLaw L B D)
    (hu : u ∈ V) (hs : u^2 ∉ level L V P) (hv : ∀ y, D y ∈ V)
    (s : ℝ) (p : Y → X → ℝ) (c : Y → ℝ)
    (hp : ∀ y, p y ∈ P) (he : ∀ y, s • D y = p y + c y • u) : c^2 ∈ B := by
  obtain ⟨l,r,hl,hr,hd⟩ := h
  let F := fun x y => s^2*l x y - p y x*(s*D y x + c y*u x)
  let G := fun x y => s^2*r x y
  have hx (y) : (fun x => F x y) ∈ level L V P := by
    exact Submodule.sub_mem _
      ((le_sup_left : L ≤ level L V P) (L.smul_mem (s^2) (hl y)))
      ((le_sup_right : P*V ≤ level L V P)
        (mul_mem_mul (hp y) (V.add_mem (V.smul_mem s (hv y)) (V.smul_mem (c y) hu))))
  have hy (x) : G x ∈ B := B.smul_mem (s^2) (hr x)
  apply recover_right hs F G hx hy
  intro x y
  have hm := congrFun (he y) x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hm
  simp only [Pi.pow_apply,F,G]
  rw [show p y x = s * D y x - c y * u x from eq_sub_of_add_eq hm.symm]
  linear_combination (s^2) * hd x y

theorem Pivot.all_coefficients (h : Pivot L V P u) (hs : SquareLaw L B D)
    (hd : ∀ y, D y ∈ P ⊔ line u) (l : (X → ℝ) →ₗ[ℝ] ℝ) :
    (fun y => l (D y))^2 ∈ B := by
  have he (y) : ∃ p ∈ P, ∃ c : ℝ, D y = p + c • u := by
    obtain ⟨p,hp,v,hv,eq⟩ := mem_sup.mp (hd y)
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hv
    exact ⟨p,hp,c,eq.symm⟩
  choose p hp c he' using he
  apply square_from_near (u := c)
  filter_upwards [h.tilt_out l] with t ht
  refine hs.coefficient h.2.1 ht (fun y => h.2.2.1.1 (hd y)) (1+t*l u)
    (fun y => tilt u l t (p y)) _ (fun y => ⟨p y,hp y,rfl⟩) ?_
  intro y
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,he']
  exact new_coordinate u (p y) (c y) l t

def rows (D : Y → X → ℝ) := family fun x y => D y x

omit [Fintype Y] in
theorem rows_functional {w : Y → ℝ} (hw : w ∈ rows D) :
    ∃ l : (X → ℝ) →ₗ[ℝ] ℝ, ∀ y, l (D y) = w y := by
  obtain ⟨a,rfl⟩ := (mem_span_range_iff_exists_fun ℝ).mp hw
  refine ⟨∑ x, a x • LinearMap.proj x,fun y => ?_⟩
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    Finset.sum_apply,Pi.smul_apply]

theorem Pivot.product (h : Pivot L V P u) (hs : SquareLaw L B D)
    (hd : ∀ y, D y ∈ P ⊔ line u) : rows D * rows D ≤ B := by
  apply of_squares
  intro w hw
  obtain ⟨l,he⟩ := rows_functional hw
  rw [← funext he]
  exact h.all_coefficients hs hd l

end LogRank.Paired
