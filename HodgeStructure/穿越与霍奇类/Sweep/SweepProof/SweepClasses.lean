import SweepLayers

/-! The preceding statement descends to actual classes modulo
coboundaries. Surjectivity and injectivity have different assumptions. -/

namespace Sweep

variable {G F B V : Type*} [Group G] [Group F] [Group B] [AddCommGroup V]
    [DistribMulAction B V]

def Related (r : G →* B) (d e : G → V) : Prop :=
  ∃ v : V, ∀ x, d x = e x + (r x • v - v)

def gauge (r : G →* B) {A : Type*} (read : A → G → V) : Setoid A where
  r a b := Related r (read a) (read b)
  iseqv := by
    constructor
    · intro a
      exact ⟨0, fun x => by rw [smul_zero, sub_self, add_zero]⟩
    · intro a b h
      obtain ⟨v,hv⟩ := h
      refine ⟨-v,fun x => ?_⟩
      rw [hv, smul_neg]
      abel
    · intro a b c h₁ h₂
      obtain ⟨v,hv⟩ := h₁
      obtain ⟨w,hw⟩ := h₂
      refine ⟨v+w,fun x => ?_⟩
      rw [hv, hw, smul_add]
      abel

variable [MulAction G F] (i : F →* G) (r : G →* B)

abbrev BaseZ (B V : Type*) [Group B] [AddCommGroup V] [DistribMulAction B V] :=
  {a : B → V // Coc (MonoidHom.id B) a}

abbrev InvZ (V : Type*) [AddCommGroup V] [DistribMulAction B V] :=
  {u : F → V // Coc (r.comp i) u ∧ ∀ g : G, ∃ w : V, Transport i r u g w}

def readBase (B V : Type*) [Group B] [AddCommGroup V] [DistribMulAction B V] :
    Setoid (BaseZ B V) := gauge (MonoidHom.id B) Subtype.val

def readInv (V : Type*) [AddCommGroup V] [DistribMulAction B V] :
    Setoid (InvZ i r V) := gauge (r.comp i) Subtype.val

theorem pullCoc (a : BaseZ B V) : Coc r (fun g => a.val (r g)) := by
  intro g h
  dsimp only
  rw [map_mul, a.property]
  rfl

def resZ (c : Crossed i) (a : BaseZ B V) : InvZ i r V :=
  ⟨fun x => a.val (r (i x)), by
    constructor
    · intro x y
      dsimp only
      rw [map_mul, map_mul, a.property]
      rfl
    · exact fun g => ⟨_,transport_of_extension c (pullCoc r a) (fun _ => rfl) g⟩⟩

def pull (c : Crossed i) : Quotient (readBase B V) → Quotient (readInv i r V) :=
  Quotient.map (resZ i r c) (by
    intro a b hab
    obtain ⟨v,hv⟩ := hab
    exact ⟨v,fun x => hv (r (i x))⟩)

theorem coboundary (a : BaseZ B V) (v : V) :
    Coc (MonoidHom.id B) (fun b => a.val b + (b • v - v)) := by
  intro x y
  dsimp only [MonoidHom.id_apply]
  rw [a.property, mul_smul, smul_add, smul_sub]
  simp only [MonoidHom.id_apply]
  abel

theorem sameClass (c : Crossed i) (hc : NoFix i r V) (hr : Function.Surjective r)
    {a b : BaseZ B V} (e : Related (r.comp i) (resZ i r c a).val (resZ i r c b).val) :
    Related (MonoidHom.id B) a.val b.val := by
  obtain ⟨v,hv⟩ := e
  let b' : BaseZ B V := ⟨_, coboundary b v⟩
  let u := (resZ i r c a).val
  have ea : ∀ x, a.val (r (i x)) = u x := fun _ => rfl
  have eb : ∀ x, b'.val (r (i x)) = u x := fun x => (hv x).symm
  refine ⟨v,fun x => ?_⟩
  obtain ⟨g,rfl⟩ := hr x
  exact unique hc (transport_of_extension c (pullCoc r a) ea g)
                   (transport_of_extension c (pullCoc r b') eb g)

theorem injective (c : Crossed i) (hc : NoFix i r V) (hr : Function.Surjective r) :
    Function.Injective (pull (V:=V) i r c) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro a b hab
  apply Quotient.sound
  exact sameClass i r c hc hr (Quotient.exact (s:=readInv i r V) (a:=resZ i r c a) (b:=resZ i r c b) hab)

theorem surjective (c : Crossed i) (hc : NoFix i r V) (hr : Function.Surjective r)
    (hv : NoIntertwiner r V) : Function.Surjective (pull (V:=V) i r c) := by
  intro y
  refine Quotient.inductionOn y ?_
  intro u
  obtain ⟨d,⟨hd,hdu⟩,_⟩ := factors c hc hr hv u.property.1 u.property.2
  refine ⟨Quotient.mk (readBase B V) ⟨d,hd⟩, ?_⟩
  have h : resZ i r c (V:=V) ⟨d,hd⟩ = u := Subtype.ext (funext hdu)
  exact congrArg (Quotient.mk (readInv i r V)) h

variable {k U W H : Type*} [Ring k]
    [AddCommGroup U] [AddCommGroup W] [AddCommGroup H]
    [Module k V] [Module k U] [Module k W] [Module k H]
    [DistribMulAction B U] [DistribMulAction B W] [DistribMulAction B H]

theorem bijection (e : Layers k B U H W) (a : Two k U) (b : Two k W)
    (t : Wide k V) (h : Irred k B V) (ha : StableParts a t B)
    (hb : StableParts b t B) {lift : G → H} (he : Evaluation r k V lift)
    (c : Crossed i) (hc : NoFix i r V) (hr : Function.Surjective r) :
    Function.Bijective (pull (V:=V) i r c) :=
  ⟨injective i r c hc hr, surjective i r c hc hr (noKernelMap e a b t h ha hb he)⟩

end Sweep
