module

public import FixedXC.Routing

/-! Every possible direction of transition has a fixed table. An equal pair
is reserved for a colour with no change of dominant coordinate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Power

open PolygonXC.Share

variable {X S : Type} {r t k b h m z : ℕ} {K : ℝ}
  {U V : Fin t → Row r} {A : Fin t → X → Row r}

abbrev Branch (m z h : ℕ) := (Fin m × Fin z) × (Fin h × Fin h)

def next (L : Layout X S k) (H : Fin m → Fin t → Fin z) (h : ℕ) :
    Layout (Fin t × X) (Branch m z h × S) k where
  tag v := L.tag v.2
  inside s := region (fun i => H s.1.1.1 i = s.1.1.2) (L.inside s.2)

theorem partition_next (L : Layout X S k) (H : Fin m → Fin t → Fin z)
    (a : Fin m) (p : Fin z → Fin h × Fin h) (w : Fin z → X → S)
    (hw : ∀ l, Partition L (w l)) :
    Partition (next L H h) (fun x => (((a,H a x.1),p (H a x.1)),w (H a x.1) x.2)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  simp only [next,region,Prod.mk.injEq,true_and,eq_self,hw (H a i) x y]
  constructor
  · rintro ⟨e,hg⟩
    rw [e]
    exact ⟨⟨rfl,rfl⟩,hg⟩
  · rintro ⟨⟨e,_⟩,hg⟩
    exact ⟨e,by rwa [e] at hg⟩

structure Conditions (U V : Fin t → Row r) (A : Fin t → X → Row r) (K : ℝ)
    (h b : ℕ) : Prop where
  g : Guarded U V A K
  hk : 1 < K
  hl : 4*r ≤ K*K
  hK : 2*r ≤ K
  hr : r ≤ h
  hb : 1 ≤ b

def Sends (tag : X → Fin k) (R : X → Prop) (T : Fin t → Tile X b)
    (U V : Fin t → Row r) (A : Fin t → X → Row r) (p q : Fin r)
    (D : Tile (Fin t × X) (rate t h * b)) : Prop :=
  (p < q → ∀ (a : Fin t) (c : Row r) (Y : Fin t → Prop), Major (U a) c p → Major (V a) c q →
      (∀ i, Y i → i ≠ a → Steady (U i) (V i) c) →
      (∀ i x, 0 ≤ eval (A i x) c) →
      (T a).serves tag R (fun x => eval (A a x) c) →
      D.serves (tag ∘ Prod.snd) (region Y R) (total A c)) ∧
  (p = q → ∀ (c : Row r) (Y : Fin t → Prop),
      (∀ i, Y i → Steady (U i) (V i) c) → (∀ i x, 0 ≤ eval (A i x) c) →
      D.serves (tag ∘ Prod.snd) (region Y R) (total A c))

theorem Conditions.tables [Fintype X] [Nonempty X] (hc : Conditions U V A K h b)
    (hr : 0 < r) (L : Layout X S k) (T : Fin t → S → Tile X b) :
    ∃ D : (Fin h × Fin h) → S → Tile (Fin t × X) (rate t h * b),
      ∀ (p q : Fin r) (s : S), Sends L.tag (L.inside s) (fun i => T i s) U V A p q
        (D (Fin.castLE hc.hr p,Fin.castLE hc.hr q) s) := by
  classical
  have unit : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let f := Fin.castLE hc.hr
  let inv := Function.invFun f
  have hin (p) : inv (f p) = p := Function.leftInverse_invFun
    (show Function.Injective f from fun i j e => Fin.ext (congrArg (fun x : Fin h => x.val) e)) p
  have choice (p q : Fin r) (s : S) : ∃ D : Tile (Fin t × X) (rate t h * b),
      Sends L.tag (L.inside s) (fun i => T i s) U V A p q D := by
    by_cases hp : p < q
    · obtain ⟨d⟩ := hc.g.wide hc.hk hp
      obtain ⟨D,hD⟩ := d.transmit hc.g hc.hk hc.hl hc.hK hc.hr hc.hb
        (fun i => T i s) L.tag (L.inside s)
      exact ⟨D,fun _ => hD,fun he => False.elim (hp.ne he)⟩
    · obtain ⟨D,hD⟩ := hc.g.idle hc.hk hc.hl hc.hr hc.hb L.tag (L.inside s)
      exact ⟨D,fun he => False.elim (hp he),fun _ => hD⟩
  choose E he using choice
  refine ⟨fun d s => E (inv d.1) (inv d.2) s, fun p q s => ?_⟩
  simpa only [f,hin] using he p q s

end FixedXC.Power
