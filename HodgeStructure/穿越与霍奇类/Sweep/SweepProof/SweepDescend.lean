import SweepExtend

/-! Descent through the second projection and its uniqueness. -/
namespace Sweep
variable {F G B V : Type*} [Group F] [Group G] [Group B] [AddCommGroup V]
    [DistribMulAction B V]

/-- An equivariant additive map on the kernel, represented by arbitrary
values off the kernel. No topology or Hodge statement is implicit. -/
structure KernelMap (r : G →* B) (d : G → V) : Prop where
  add : ∀ x y, r x = 1 → r y = 1 → d (x*y) = d x + d y
  equiv : ∀ g x, r x = 1 → d (g*x*g⁻¹) = r g • d x

def NoIntertwiner (r : G →* B) (V : Type*) [AddCommGroup V]
    [DistribMulAction B V] : Prop :=
  ∀ d : G → V, KernelMap r d → ∀ x, r x = 1 → d x = 0

variable {r : G →* B} {d : G → V}

theorem one (hd : Coc r d) : d 1 = 0 := by
  have eq := hd 1 1
  rw [one_mul, map_one, one_smul] at eq
  exact (add_left_cancel (show d 1 + d 1 = d 1 + 0 by rw [← eq, add_zero]))

theorem kernel (hd : Coc r d) : KernelMap r d := by
  constructor
  · intro x y hx _
    rw [hd, hx, one_smul]
  · intro g x hx
    have eq := hd g g⁻¹
    rw [mul_inv_cancel, one hd] at eq
    rw [hd, hd, map_mul, hx, mul_one, add_right_comm, ← eq, zero_add]

theorem constant (hd : Coc r d) (hv : NoIntertwiner r V) {x y : G}
    (h : r x = r y) : d x = d y := by
  have eq := hd (x*y⁻¹) y
  have hk : r (x*y⁻¹) = 1 := by rw [map_mul, h, map_inv, mul_inv_cancel]
  rw [inv_mul_cancel_right, hv d (kernel hd) _ hk, hk, one_smul, zero_add] at eq
  exact eq

theorem descend (hr : Function.Surjective r) (hd : Coc r d) (hv : NoIntertwiner r V) :
    ∃! a : B → V, Coc (MonoidHom.id B) a ∧ ∀ x, a (r x) = d x := by
  let s := fun b => Classical.choose (hr b)
  have hs : ∀ b, r (s b) = b := fun b => Classical.choose_spec (hr b)
  let a := fun b => d (s b)
  have ha : ∀ x, a (r x) = d x := fun x => constant hd hv (hs _)
  refine ⟨a, ⟨?_,ha⟩, ?_⟩
  · intro b c
    obtain ⟨x,rfl⟩ := hr b
    obtain ⟨y,rfl⟩ := hr c
    rw [← map_mul, ha, ha, ha, hd]
    rfl
  · intro a' h
    funext b
    obtain ⟨x,rfl⟩ := hr b
    rw [h.2, ha]

variable [MulAction G F] {i : F →* G} {u : F → V}

theorem transport_of_extension (c : Crossed i) (hd : Coc r d)
    (hd' : ∀ x, d (i x) = u x) (g : G) : Transport i r u g (d g) := by
  intro x
  rw [← hd', ← hd', ← hd, c.equiv, hd]

theorem factors (c : Crossed i) (h : NoFix i r V) (hr : Function.Surjective r)
    (hv : NoIntertwiner r V) (hu : Coc (r.comp i) u)
    (hi : ∀ g : G, ∃ w : V, Transport i r u g w) :
    ∃! a : B → V, Coc (MonoidHom.id B) a ∧ ∀ x, a (r (i x)) = u x := by
  obtain ⟨d,hd,hd'⟩ := extend c h hu hi
  obtain ⟨a,⟨ha,ha'⟩,uniq⟩ := descend hr hd hv
  refine ⟨a,⟨ha,fun x => (ha' _).trans (hd' x)⟩, ?_⟩
  intro b hb
  apply uniq b
  refine ⟨hb.1,?_⟩
  intro g
  have hk : Coc r (fun z => b (r z)) := by
    intro z w
    dsimp only
    rw [map_mul, hb.1]
    rfl
  exact unique h (transport_of_extension c hk hb.2 g) (transport_of_extension c hd hd' g)

end Sweep
