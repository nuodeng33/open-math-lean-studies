import SexticWeights
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Sextic

variable {Y A B C G : Type*} [Group G] [MulAction G Y]

def lineCount [Fintype Y] [DecidableEq Y] [DecidableEq A]
    (g : G) (v : Y) (p : Y → A) (a : A) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => p i = a), if g • i = v then 1 else 0

theorem oneProfile [Fintype Y] [DecidableEq Y] [DecidableEq A]
    (g : G) (v : Y) (p : Y → A) (a : A) :
    lineCount g v p a = (if p (g⁻¹ • v) = a then 1 else 0) := by
  unfold lineCount
  simp only [smul_eq_iff_eq_inv_smul,Finset.sum_ite_eq',Finset.mem_filter,Finset.mem_univ,
    true_and]

theorem fixLabel [Fintype Y] [DecidableEq Y] [DecidableEq A] [MulAction G A]
    (g : G) (v : Y) (p : Y → A) (a : A)
    (equiv : ∀ (h : G) (y : Y), p (h • y) = h • p y) :
    lineCount g v p a = (if g • a = p v then 1 else 0) := by
  rw [oneProfile]
  simp only [equiv,inv_smul_eq_iff]
  simp only [eq_comm (a := g • a)]

variable [MulAction G A] [MulAction G B] [MulAction G C]

def baseRow (G : Type*) [Group G] [MulAction G A] [MulAction G B] [MulAction G C]
    (v : A × B × C) : Rows G v := ⟨v,MulAction.mem_orbit_self v⟩

theorem labelMatch [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (v : A × B × C) [Fintype (Rows G v)] (g : G) (a : A) (b : B) (c : C) :
    lineCount g (baseRow G v) (first G v) a = (if g • a = v.1 then 1 else 0) ∧
    lineCount g (baseRow G v) (second G v) b = (if g • b = v.2.1 then 1 else 0) ∧
    lineCount g (baseRow G v) (third G v) c = (if g • c = v.2.2 then 1 else 0) := by
  exact ⟨fixLabel g (baseRow G v) (first G v) a (fun _ _ => rfl),
    fixLabel g (baseRow G v) (second G v) b (fun _ _ => rfl),
    fixLabel g (baseRow G v) (third G v) c (fun _ _ => rfl)⟩

variable [MulAction.IsPretransitive G A] [MulAction.IsPretransitive G B]
    [MulAction.IsPretransitive G C] [Fintype G] [Fintype A]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]

theorem source (v : A × B × C) (a : A) (b : B) (c : C)
    (w : ∀ g : G, (if g • a = v.1 then 1 else 0) +
        (if g • b = v.2.1 then 1 else 0) + (if g • c = v.2.2 then 1 else 0) = 1) :
    letI : Fintype (Rows G v) := finiteRows G v
    let t := Fintype.card (Rows G v)
    let p := first G v
    let q := second G v
    let u := third G v
    (t = 3 ∨ t = 4 ∨ t = 6) ∧
    width p a ≤ 2 ∧ width q b ≤ 2 ∧ width u c ≤ 2 ∧
    Split p q u a b c ∧
    (∀ g : G, lineCount g (baseRow G v) p a +
        lineCount g (baseRow G v) q b + lineCount g (baseRow G v) u c = 1) ∧
    (t = 6 → Fintype.card A = 3 ∧ ∀ l, width p l = 2 ∧
        ∀ g : G, lineCount g (baseRow G v) p l = (if g • l = v.1 then 1 else 0)) := by
  let _ : Fintype (Rows G v) := finiteRows G v
  obtain ⟨hc,hp,hq,hu,six⟩ := cmRows v a b c w
  refine ⟨hc,hp a,hq b,hu c,orbitSplit G v a b c (fun g => splitOfSum (w g)),?_,?_⟩
  · intro g
    obtain ⟨x,y,z⟩ := labelMatch v g a b c
    rw [x,y,z]
    exact w g
  · intro ht
    obtain ⟨ha,h⟩ := six ht
    exact ⟨ha,fun l => ⟨h l,fun g => (labelMatch v g l b c).1⟩⟩

end Sextic
