import JetLayer

/-! The groups K m represent one weight. K 0 may be the base, with zero row. -/
namespace JetTower
open JetLayer

structure Tower (c : ℕ) (Z : Type) [AddCommGroup Z] where
  K : ℕ → Type
  A : ℕ → Type
  B : ℕ → Type
  [kGroup : ∀ m, AddCommGroup (K m)]
  [aGroup : ∀ m, AddCommGroup (A m)]
  [bGroup : ∀ m, AddCommGroup (B m)]
  aug : ∀ m, K m →+ Z
  onto : ∀ m, Function.Surjective (aug m)
  res : ∀ {m t}, t ≤ m → K m →+ K t
  comp : ∀ {m t s} (h : t ≤ m) (g : s ≤ t) (x : K m),
      res g (res h x) = res (g.trans h) x
  same : ∀ {m t} (h : t ≤ m) (x : K m), aug t (res h x) = aug m x
  row : ∀ m, Row c m (A m) (B m)
  rep : ∀ m, A m →+ K m
  covers : ∀ m, ∀ x : K m, aug m x = 0 → ∃ z, rep m z = x
  dies : ∀ m b, rep m ((row m).boundary b) = 0
  cutoff : ∀ {m t} (h : t ≤ m) k, t*c ≤ k →
      ∀ v ∈ (row m).F k, res h (rep m v) = 0

attribute [instance] Tower.kGroup Tower.aGroup Tower.bGroup

namespace Tower

variable {c : ℕ} {Z : Type} [AddCommGroup Z] (T : Tower c Z)
  {m t : ℕ} (hc : 2 ≤ c)

include hc in
theorem agrees (hm : 2*t ≤ m) (h : t ≤ m)
    (x y : T.K m) (he : T.aug m x = T.aug m y) : T.res h x = T.res h y := by
  obtain ⟨v,hv⟩ := T.covers m (x-y) (by rw [map_sub,he,sub_self])
  have hz := (T.row m).transfer ((T.res h).comp (T.rep m)) hc hm
    (fun b => by rw [AddMonoidHom.comp_apply,T.dies,map_zero]) (T.cutoff h) v
  rwa [AddMonoidHom.comp_apply,hv,map_sub,sub_eq_zero] at hz

noncomputable def sectionAt (m : ℕ) (z : Z) : T.K m :=
  Classical.choose (T.onto m z)

theorem sectionSpec (m : ℕ) (z : Z) : T.aug m (T.sectionAt m z) = z :=
  Classical.choose_spec (T.onto m z)

noncomputable def lift (z : Z) (t : ℕ) : T.K t :=
  T.res (show t ≤ 2*t by omega) (T.sectionAt (2*t) z)

theorem over (z : Z) (t : ℕ) : T.aug t (T.lift z t) = z := by
  rw [lift,T.same,T.sectionSpec]

include hc in
theorem rigid (hm : 2*t ≤ m) (h : t ≤ m) (x : T.K m) :
    T.res h x = T.lift (T.aug m x) t := by
  have g : t ≤ 2*t := by omega
  have hs := T.agrees hc (m:=2*t) le_rfl g (T.res hm x)
    (T.sectionAt (2*t) (T.aug m x)) (by rw [T.same,T.sectionSpec])
  rw [T.comp hm g] at hs
  exact hs

include hc in
theorem coherent (z : Z) {m t : ℕ} (h : t ≤ m) :
    T.res h (T.lift z m) = T.lift z t := by
  have hm : m ≤ 2*m := by omega
  change T.res h (T.res hm (T.sectionAt (2*m) z)) = _
  rw [T.comp hm h,T.rigid hc (by omega),T.sectionSpec]

include hc in
theorem unique (z : Z) :
    ∃! x : ∀ m, T.K m, (∀ m, T.aug m (x m) = z) ∧
      ∀ m t (h : t ≤ m), T.res h (x m) = x t := by
  refine ⟨T.lift z,⟨T.over z,fun _ _ h => T.coherent hc z h⟩,?_⟩
  intro x hx
  funext t
  have h : t ≤ 2*t := by omega
  have hs := T.rigid hc le_rfl h (x (2*t))
  rwa [hx.1,hx.2] at hs

end Tower
end JetTower
