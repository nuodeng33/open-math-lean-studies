module

public import Mathlib.Order.Fin.Basic
public import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Order.Fin.Tuple
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi

/-!
An explicit Erdős–Rado finite Ramsey bound on increasing tuples.
The recursion adds one exponential level for every extra coordinate.
-/

@[expose] public section

set_option autoImplicit false

namespace FixedXC.Ramsey

/-- A tower-height bound with the colour count and sample size explicit. -/
def bound (n c : ℕ) : ℕ → ℕ
  | 0 => n
  | 1 => c * n
  | k+2 =>
    let t := bound n c (k+1)
    (c ^ (t ^ (k+1)) + 1) ^ t

variable {C : Type*} {k N L p : ℕ}

private def Uniform (f : (Fin (k+1) → Fin N) → C)
    (e : Fin p → Fin N) (s : Finset (Fin N)) : Prop :=
  ∀ (t : Fin k → Fin p) (x y : Fin N),
    (x ∈ s ∨ x ∈ Set.range e) → (y ∈ s ∨ y ∈ Set.range e) →
    (∀ i, x < e (t i)) → (∀ i, y < e (t i)) →
    f (Fin.cons x (e ∘ t)) = f (Fin.cons y (e ∘ t))

private theorem keep_uniform {f : (Fin (k+1) → Fin N) → C}
    {e : Fin p → Fin N} {s : Finset (Fin N)} (hs : Uniform f e s)
    {a : Fin N} (ha : a ∈ s) (he : ∀ i, a < e i)
    {u : Finset (Fin N)} (hu : u ⊆ s)
    (h : ∀ x ∈ u, ∀ y ∈ u, ∀ i : Fin k → Fin (p+1),
      f (Fin.cons x ((Fin.cons a e : Fin (p+1) → Fin N) ∘ i)) =
      f (Fin.cons y ((Fin.cons a e : Fin (p+1) → Fin N) ∘ i))) :
    Uniform f (Fin.cons a e) u := by
  let g : Fin (p+1) → Fin N := Fin.cons a e
  have hmem (z : Fin N) (hz : z ∈ u ∨ z ∈ Set.range g) : z ∈ s ∨ z ∈ Set.range e := by
    rcases hz with hz | ⟨i, rfl⟩
    · exact Or.inl (hu hz)
    cases i using Fin.cases with
    | zero => exact Or.inl (by simpa only [g, Fin.cons_zero] using ha)
    | succ i => exact Or.inr ⟨i, by simp [g]⟩
  have hsmall (z : Fin N) (hz : z ∈ u ∨ z ∈ Set.range g) (hlt : z < a) : z ∈ u := by
    rcases hz with hz | ⟨i, rfl⟩
    · exact hz
    cases i using Fin.cases with
    | zero => simp [g] at hlt
    | succ i =>
      simp only [g, Fin.cons_succ] at hlt
      exact ((he i).not_ge hlt.le).elim
  intro t x y hx hy hxt hyt
  by_cases hk : ∀ i, t i ≠ 0
  · let v (i : Fin k) := (t i).pred (hk i)
    have hv : g ∘ t = e ∘ v := by
      funext i
      have hh := Fin.succ_pred _ (hk i)
      change g (t i) = e (v i)
      rw [← hh]
      simp only [v, g, Fin.cons_succ]
    change f (Fin.cons x (g ∘ t)) = f (Fin.cons y (g ∘ t))
    rw [hv]
    refine hs v x y (hmem x hx) (hmem y hy) (fun i ↦ ?_) (fun i ↦ ?_)
    · exact (hxt i).trans_eq (congrFun hv i)
    · exact (hyt i).trans_eq (congrFun hv i)
  push Not at hk
  obtain ⟨i, hi⟩ := hk
  exact h x (hsmall x hx (by simpa [hi] using hxt i))
    y (hsmall y hy (by simpa [hi] using hyt i)) t


private theorem stabilize [Fintype C] [Nonempty C] (f : (Fin (k+1) → Fin N) → C)
    (hk : 0 < k)
    (hN : (Fintype.card C ^ (L ^ k) + 1) ^ L ≤ N) (p : ℕ) (hp : p ≤ L) :
    ∃ (e : Fin p → Fin N) (s : Finset (Fin N)), StrictMono e ∧
      (Fintype.card C ^ (L ^ k) + 1) ^ (L-p) ≤ s.card ∧
      (∀ x ∈ s, ∀ i, x < e i) ∧ Uniform f e s := by
  classical
  induction p with
  | zero =>
    refine ⟨Fin.elim0, Finset.univ, fun i ↦ Fin.elim0 i, by simpa using hN,
      fun _ _ i ↦ Fin.elim0 i, ?_⟩
    exact fun t ↦ Fin.elim0 (t ⟨0, hk⟩)
  | succ p ih =>
    obtain ⟨e, s, he, hcard, hsep, hun⟩ := ih (Nat.le_of_succ_le hp)
    have hn : s.Nonempty := Finset.card_pos.mp
      (le_trans (Nat.one_le_pow _ _ (Nat.succ_pos _)) hcard)
    let a := s.max' hn
    have ha : a ∈ s := s.max'_mem hn
    let g : Fin (p+1) → Fin N := Fin.cons a e
    let data (x : Fin N) (i : Fin k → Fin (p+1)) := f (Fin.cons x (g ∘ i))
    let T := Fintype.card C ^ (L ^ k)
    let R := (T+1) ^ (L-(p+1))
    have hcap : (Finset.univ : Finset ((Fin k → Fin (p+1)) → C)).card ≤ T := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_le_pow_right Fintype.card_pos (Nat.pow_le_pow_left hp _)
    have hn' : T * R ≤ (s.erase a).card := by
      rw [Finset.card_erase_of_mem ha]
      rw [show L-p = (L-(p+1))+1 by omega, pow_succ', add_mul, one_mul] at hcard
      have hR : 0 < R := Nat.one_le_pow _ _ (Nat.succ_pos _)
      change T * R + R ≤ s.card at hcard
      omega
    have hmap (x) (_ : x ∈ s.erase a) := Finset.mem_univ (data x)
    obtain ⟨b, _, hb⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      hmap Finset.univ_nonempty ((Nat.mul_le_mul_right R hcap).trans hn')
    let u := (s.erase a).filter (fun x ↦ data x = b)
    have hu (x : Fin N) (hx : x ∈ u) : x ∈ s ∧ x < a ∧ data x = b := by
      obtain ⟨hx, hxb⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxne, hxs⟩ := Finset.mem_erase.mp hx
      exact ⟨hxs, lt_of_le_of_ne (s.le_max' x hxs) hxne, hxb⟩
    refine ⟨g, u, Fin.strictMono_cons.mpr ⟨hsep a ha, he⟩, hb, ?_, ?_⟩
    · intro x hx i
      cases i using Fin.cases with
      | zero => simpa only [g, Fin.cons_zero] using (hu x hx).2.1
      | succ i => simpa only [g, Fin.cons_succ] using hsep x (hu x hx).1 i
    · exact keep_uniform hun ha (hsep a ha) (fun {x} hx ↦ (hu x hx).1)
        (fun x hx y hy i ↦ congrFun ((hu x hx).2.2.trans (hu y hy).2.2.symm) i)


private theorem regular [Fintype C] [Nonempty C] (n : ℕ)
    (hN : bound n (Fintype.card C) (k+1) ≤ N) (f : (Fin (k+1) → Fin N) → C) :
    ∃ (e : Fin n ↪o Fin N) (a : C), ∀ t : Fin (k+1) ↪o Fin n, f (e ∘ t) = a := by
  classical
  induction k generalizing N with
  | zero =>
    rw [bound] at hN
    let g (x : Fin N) := f (fun _ ↦ x)
    obtain ⟨c, hc⟩ := Fintype.exists_le_card_fiber_of_mul_le_card g
      (n := n) (by simpa using hN)
    obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq hc
    let e := s.orderEmbOfFin hcard
    refine ⟨e, c, fun t ↦ ?_⟩
    have h : e ∘ t = fun _ ↦ e (t 0) := by
      funext i
      rw [show i = 0 by omega]
      rfl
    rw [h]
    exact (Finset.mem_filter.mp (hs (Finset.orderEmbOfFin_mem s hcard (t 0)))).2
  | succ k ih =>
    let L := bound n (Fintype.card C) (k+1)
    rw [bound] at hN
    obtain ⟨e, s, he, hcard, hsep, hun⟩ := stabilize f (Nat.succ_pos k) hN L le_rfl
    have hn : s.Nonempty := Finset.card_pos.mp (le_trans (Nat.one_le_pow _ _ (Nat.succ_pos _)) hcard)
    obtain ⟨a, ha⟩ := hn
    let g (i : Fin (k+1) → Fin L) := f (Fin.cons a (e ∘ i))
    obtain ⟨b, c, hb⟩ := ih le_rfl g
    let v : Fin n ↪o Fin N := b.trans (OrderEmbedding.ofStrictMono e he)
    refine ⟨v, c, fun t ↦ ?_⟩
    let w := (Fin.succOrderEmb (k+1)).trans t
    have hhead (i : Fin (k+1)) : v (t 0) < e (b (w i)) :=
      v.strictMono (t.strictMono (Fin.succ_pos _))
    have hh := hun (b ∘ w) (v (t 0)) a (Or.inr (Set.mem_range_self _))
      (Or.inl ha) hhead (fun i ↦ hsep a ha _)
    have ht : (v ∘ t) = Fin.cons (v (t 0)) (e ∘ (b ∘ w)) := by
      funext i
      cases i using Fin.cases with
      | zero => simp
      | succ i => rw [Fin.cons_succ]; rfl
    rw [ht]
    exact hh.trans (hb w)

theorem explicit [Fintype C] [Nonempty C] {n k N : ℕ}
    (hN : bound n (Fintype.card C) k ≤ N) (f : (Fin k ↪o Fin N) → C) :
    ∃ e : Fin n ↪o Fin N, ∀ i j : Fin k ↪o Fin n, f (i.trans e) = f (j.trans e) := by
  classical
  cases k with
  | zero =>
    rw [bound] at hN
    refine ⟨Fin.castLEOrderEmb hN, fun i j ↦ ?_⟩
    rw [show i = j by ext z; exact Fin.elim0 z]
  | succ k =>
    let g (t : Fin (k+1) → Fin N) :=
      if h : StrictMono t then f (OrderEmbedding.ofStrictMono t h) else Classical.arbitrary C
    obtain ⟨e, a, ha⟩ := regular n hN g
    have ff (i : Fin (k+1) ↪o Fin n) : g (e ∘ i) = f (i.trans e) := by
      unfold g
      rw [dite_eq_left (e.strictMono.comp i.strictMono)]
      rfl
    exact ⟨e, fun i j ↦ (ff i).symm.trans ((ha i).trans ((ha j).symm.trans (ff j)))⟩

end FixedXC.Ramsey
