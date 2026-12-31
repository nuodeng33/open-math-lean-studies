import SweepClasses

namespace Sweep

variable {G F B V : Type*} [Group G] [Group F] [Group B] [AddCommGroup V]
    [DistribMulAction B V] [MulAction G F] {i : F →* G} {r : G →* B} {u : F → V}

/-- A base-preserving map fixes an invariant representative pointwise. -/
theorem deck (c : Crossed i) (h : NoFix i r V) (hr : Function.Surjective r)
    (hv : NoIntertwiner r V) (hu : Coc (r.comp i) u)
    (hi : ∀ g : G, ∃ w : V, Transport i r u g w)
    (τ : F → F) (hτ : ∀ x, r (i (τ x)) = r (i x)) :
    ∀ x, u (τ x) = u x := by
  obtain ⟨a,⟨_,ha⟩,_⟩ := factors c h hr hv hu hi
  intro x
  rw [← ha, hτ, ha]

/-- An anti-invariant class is killed by two, without inverting two. -/
theorem double (c : Crossed i) (h : NoFix i r V) (hr : Function.Surjective r)
    (hv : NoIntertwiner r V) (hu : Coc (r.comp i) u)
    (hi : ∀ g : G, ∃ w : V, Transport i r u g w)
    (τ : F → F) (hτ : ∀ x, r (i (τ x)) = r (i x))
    (anti : Related (r.comp i) (fun x => u (τ x)) (fun x => - u x)) :
    Related (r.comp i) (fun x => u x + u x) 0 := by
  obtain ⟨v,hv'⟩ := anti
  refine ⟨v,fun x => ?_⟩
  dsimp only [Pi.zero_apply]
  have eq : u (τ x) = -u x + ((r.comp i) x • v - v) := hv' x
  rw [deck c h hr hv hu hi τ hτ] at eq
  rw [zero_add, add_comm, ← add_neg_cancel_left (u x) ((r.comp i) x • v - v), ← eq]

theorem half (r' : F →* B) (h₁ : Function.Injective (fun x : V => x + x))
    (h₂ : Function.Surjective (fun x : V => x + x))
    (h : Related r' (fun x => u x + u x) 0) : Related r' u 0 := by
  obtain ⟨v,hv⟩ := h
  obtain ⟨w,rfl⟩ := h₂ v
  refine ⟨w,fun x => ?_⟩
  apply h₁
  change u x + u x = (0 + (r' x • w - w)) + (0 + (r' x • w - w))
  have eq : u x + u x = 0 + (r' x • (w+w) - (w+w)) := hv x
  rw [eq,smul_add]
  abel

/-- A change of the path joining the basepoint to its deck translate
conjugates the induced map on the base and acts on coefficients. -/
theorem deckPath (c : Crossed i) (h : NoFix i r V) (hr : Function.Surjective r)
    (hv : NoIntertwiner r V) (hu : Coc (r.comp i) u)
    (hi : ∀ g : G, ∃ w : V, Transport i r u g w)
    (τ : F → F) (z : B) (hτ : ∀ x, r (i (τ x))*z = z*r (i x)) :
    Related (r.comp i) (fun x => z⁻¹ • u (τ x)) u := by
  obtain ⟨a,⟨ha,ha'⟩,_⟩ := factors c h hr hv hu hi
  refine ⟨-(z⁻¹ • a z),fun x => ?_⟩
  have eq := congrArg a (hτ x)
  rw [ha,ha,ha',ha'] at eq
  simp only [MonoidHom.id_apply] at eq
  have hz : z⁻¹ * r (i (τ x)) = r (i x) * z⁻¹ := by
    rw [← mul_inv_cancel_right (z⁻¹ * r (i (τ x))) z, mul_assoc z⁻¹,
      hτ, inv_mul_cancel_left]
  have hw := congrArg (z⁻¹ • ·) eq
  simp only [smul_add, inv_smul_smul] at hw
  rw [← mul_smul, hz, mul_smul] at hw
  dsimp only [MonoidHom.comp_apply]
  rw [smul_neg]
  exact (eq_sub_of_add_eq hw).trans (by abel)

theorem doublePath (c : Crossed i) (h : NoFix i r V) (hr : Function.Surjective r)
    (hv : NoIntertwiner r V) (hu : Coc (r.comp i) u)
    (hi : ∀ g : G, ∃ w : V, Transport i r u g w)
    (τ : F → F) (z : B) (hτ : ∀ x, r (i (τ x))*z = z*r (i x))
    (anti : Related (r.comp i) (fun x => z⁻¹ • u (τ x)) (fun x => -u x)) :
    Related (r.comp i) (fun x => u x + u x) 0 := by
  obtain ⟨v,hv'⟩ := anti
  obtain ⟨w,hw⟩ := deckPath c h hr hv hu hi τ z hτ
  refine ⟨v-w,fun x => ?_⟩
  have eq : u x + ((r.comp i) x • w - w) = -u x + ((r.comp i) x • v - v) :=
    (hw x).symm.trans (hv' x)
  dsimp only [Pi.zero_apply]
  rw [zero_add,smul_sub]
  calc
    u x + u x = u x + (u x + ((r.comp i) x • w - w)) - ((r.comp i) x • w - w) := by abel
    _ = _ := by rw [eq]; abel

variable {k U W H : Type*} [Ring k]
    [AddCommGroup U] [AddCommGroup W] [AddCommGroup H]
    [Module k V] [Module k U] [Module k W] [Module k H]
    [DistribMulAction B U] [DistribMulAction B W] [DistribMulAction B H]

theorem antiVanishes (e : Layers k B U H W) (a : Two k U) (b : Two k W)
    (t : Wide k V) (h : Irred k B V) (ha : StableParts a t B)
    (hb : StableParts b t B) {lift : G → H} (he : Evaluation r k V lift)
    (c : Crossed i) (hc : NoFix i r V) (hr : Function.Surjective r)
    (hu : Coc (r.comp i) u) (hi : ∀ g : G, ∃ w : V, Transport i r u g w)
    (τ : F → F) (hτ : ∀ x, r (i (τ x)) = r (i x))
    (anti : Related (r.comp i) (fun x => u (τ x)) (fun x => - u x))
    (hd : Function.Bijective (fun x : V => x+x)) :
    Related (r.comp i) u 0 :=
  half _ hd.1 hd.2
    (double c hc hr (noKernelMap e a b t h ha hb he) hu hi τ hτ anti)

theorem antiPathVanishes (e : Layers k B U H W) (a : Two k U) (b : Two k W)
    (t : Wide k V) (h : Irred k B V) (ha : StableParts a t B)
    (hb : StableParts b t B) {lift : G → H} (he : Evaluation r k V lift)
    (c : Crossed i) (hc : NoFix i r V) (hr : Function.Surjective r)
    (hu : Coc (r.comp i) u) (hi : ∀ g : G, ∃ w : V, Transport i r u g w)
    (τ : F → F) (z : B) (hτ : ∀ x, r (i (τ x))*z = z*r (i x))
    (anti : Related (r.comp i) (fun x => z⁻¹ • u (τ x)) (fun x => -u x))
    (hd : Function.Bijective (fun x : V => x+x)) :
    Related (r.comp i) u 0 :=
  half _ hd.1 hd.2
    (doublePath c hc hr (noKernelMap e a b t h ha hb he) hu hi τ z hτ anti)

end Sweep
