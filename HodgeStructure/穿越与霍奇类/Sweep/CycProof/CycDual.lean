import CycQuot

/-! The norm-kernel estimate uses an integral pairing on the full
    invariant lattice, not on a non-saturated character subspace. -/
namespace CycDual
open CycGauge CycLevels CycTable CycPair

variable {N : ℕ} [NeZero N]
  {R D V : Type*} [AddCommGroup R] [AddCommGroup D] [AddCommGroup V]

structure Pairing (N : ℕ) [NeZero N] (R D V : Type*)
    [AddCommGroup R] [AddCommGroup D] [AddCommGroup V] where
  toD : R →+ D
  back : D →+ R
  pairD : D →+ D →+ ℤ
  pairR : R →+ R →+ ℤ
  normD : V →+ D
  onto : Function.Surjective toD
  adjoint : ∀ r x, pairD (toD r) x = pairR r (back x)
  separates : ∀ x y, (∀ z, pairD x z = pairD y z) → x = y
  dual : ∀ f : D →+ ℤ, ∃ v : V, ∀ x, pairD (normD v) x = N * f x

namespace Pairing
variable (P : Pairing N R D V)

def orthogonal (r : R) : Prop :=
  ∀ z, P.pairR r (P.back (P.toD z) - (N:ℤ) • z) = 0

theorem exactNorm {r : R} (hr : P.orthogonal r) :
    ∃ v, P.normD v = P.toD r := by
  choose z hz using P.onto
  let f (x : D) := P.pairR r (z x)
  have e (x : D) : P.pairD (P.toD r) x = N * f x := by
    have h := hr (z x)
    rw [map_sub,map_zsmul,hz,sub_eq_zero,zsmul_eq_mul] at h
    exact (P.adjoint r x).trans h
  have add (x y : D) : f (x+y) = f x + f y := by
    apply Int.eq_of_mul_eq_mul_left (a:=(N:ℤ)) (by exact_mod_cast NeZero.ne N)
    rw [mul_add,← e,← e,← e,map_add]
  let φ := AddMonoidHom.mk' f add
  obtain ⟨v,hv⟩ := P.dual φ
  exact ⟨v,P.separates _ _ fun x => (hv x).trans (e x).symm⟩

end Pairing

def simple (f : Row N) : Prop :=
  ∃ a b : Row N, mass a = 0 ∧ mass b = 0 ∧ CycTable.norm (fun i j => a i * b j) = lift f

theorem simpleUpper {f : Row N} (h : simple f) : level 1 f := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  rw [trace] at he
  have ef : conv a b = f := by
    funext i
    simpa [lift] using congrFun (congrFun he i) 0
  exact ef ▸ both ha hb

theorem simpleLower {f : Row N} (h : level 1 f) : simple f := by
  obtain ⟨a,b,ha,hb,rfl⟩ := allLevels.mp h
  exact ⟨a,b,base.mp ha,hb,trace a b⟩

theorem sumUpper (l : List (Row N)) (h : ∀ f ∈ l, simple f) :
    level 1 l.sum := by
  induction l with
  | nil =>
    refine ⟨0,by simp [mass],?_⟩
    change diff (0 : Row N) = 0
    exact funext fun _ => sub_self _
  | cons a l ih =>
    have ha := simpleUpper (h a (by simp))
    have hl := ih (fun f hf => h f (by simp [hf]))
    have hz : mass (a+l.sum) = 0 := by
      simpa only [mass,Pi.add_apply,Finset.sum_add_distrib] using
        (show mass a + mass l.sum = 0 by rw [inside ha,inside hl,add_zero])
    rw [List.sum_cons,← test hz,CycQuot.codeAdd,(test (inside ha)).mpr ha,
      (test (inside hl)).mpr hl,add_zero]

structure Data (N : ℕ) [NeZero N] (R D V : Type*)
    [AddCommGroup R] [AddCommGroup D] [AddCommGroup V] where
  P : Pairing N R D V
  slot : D →+ Row N
  compact : ∀ d, mass (slot d) = 0
  onto : ∀ f, mass f = 0 → ∃ d, slot d = f
  raw : ∀ v, ∃ l : List (Row N), (∀ f ∈ l, simple f) ∧ l.sum = slot (P.normD v)
  act : ZMod N → R →+ R
  unit : ∀ r, act 0 r = r
  compose : ∀ i j r, act (i+j) r = act i (act j r)
  equi : ∀ i r k, slot (P.toD (act i r)) k = slot (P.toD r) (k+i)
  fixed : ∀ r, (∑ i, act i r) = 0 → P.orthogonal r

namespace Data
variable (F : Data N R D V)

theorem transfer {r : R} (hz : (∑ i, F.act i r) = 0) :
    level 1 (F.slot (F.P.toD r)) := by
  obtain ⟨v,hv⟩ := F.P.exactNorm (F.fixed r hz)
  obtain ⟨l,hs,he⟩ := F.raw v
  rw [← hv,← he]
  exact sumUpper l hs

def surface : Surface N R where
  read := F.slot.comp F.P.toD
  act := F.act
  unit := F.unit
  compose := F.compose
  equi := F.equi
  compact := fun r => F.compact (F.P.toD r)
  onto := by
    intro f hf
    obtain ⟨d,hd⟩ := F.onto f hf
    obtain ⟨r,hr⟩ := F.P.onto d
    exact ⟨r, (congrArg F.slot hr).trans hd⟩
  transfer := fun _ hz => F.transfer hz

theorem three :
    Nonempty ((CycQuot.rows N ⧸ CycQuot.descended F.surface) ≃+ ZMod N) :=
  CycQuot.identified F.surface

end Data
end CycDual
