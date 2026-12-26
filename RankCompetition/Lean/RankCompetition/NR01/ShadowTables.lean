module

public import RankCompetition.NR01.ShadowResidue

/-!
# Exact endpoint tables for consecutive and separated triples
-/

@[expose] public section
set_option autoImplicit false
namespace RankCompetition.NR01.Odd.FortyTwo

def across (a b : ℕ) : Bool :=
  (List.range a).any fun k => decide (2 ≤ k ∧ k + 1 < a) && test 0 1 a (a-1) (a+b) k

def split (a b : ℕ) : Bool :=
  across a b && across b (42-a-b) && across (42-a-b) a

theorem gaps {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) (hc : a + b + 4 ≤ 42)
    (h : split a b = true) :
    (a = 14 ∧ b = 14) ∨ (a = 12 ∧ b = 15) ∨
      (a = 15 ∧ b = 12) ∨ (a = 15 ∧ b = 15) := by
  have htable : (List.range 35).all (fun u => (List.range 35).all fun v =>
      !decide (4 ≤ u ∧ 4 ≤ v ∧ u + v + 4 ≤ 42) || !split u v ||
        decide ((u = 14 ∧ v = 14) ∨ (u = 12 ∧ v = 15) ∨
          (u = 15 ∧ v = 12) ∨ (u = 15 ∧ v = 15))) = true := by
    decide +kernel
  have h' := List.all_eq_true.mp (List.all_eq_true.mp htable _ (List.mem_range.mpr
    (by omega : a < 35))) _ (List.mem_range.mpr (by omega : b < 35))
  simpa [ha,hb,hc,h] using h'

theorem terminal {r s : ℕ} (hr : r < 41) (hs : 3 ≤ s) (hl : s < r)
    (h : test 0 41 1 r 2 s = true) :
    (r = 40 ∧ s = 39) ∨ (r = 38 ∧ s = 19) ∨ (r = 37 ∧ s = 10) ∨
      (r = 31 ∧ s = 4) ∨ (r = 22 ∧ s = 3) := by
  have htable : (List.range 41).all (fun u => (List.range u).all fun v =>
      !decide (3 ≤ v) || !test 0 41 1 u 2 v ||
        decide ((u = 40 ∧ v = 39) ∨ (u = 38 ∧ v = 19) ∨ (u = 37 ∧ v = 10) ∨
          (u = 31 ∧ v = 4) ∨ (u = 22 ∧ v = 3))) = true := by
    decide +kernel
  have h' := List.all_eq_true.mp (List.all_eq_true.mp htable _ (List.mem_range.mpr hr)) _
    (List.mem_range.mpr hl)
  simpa [hs,h] using h'

theorem four_terminal {r s v : ℕ} (hr : r < 41) (hs : 4 ≤ v)
    (hv : v < s) (hl : s < r)
    (h : test 0 41 1 r 2 s = true) (h' : test 0 41 1 r 3 v = true) :
    r = 40 ∧ s = 39 ∧ v = 38 := by
  have htable : [40,38,37].all (fun u => (List.range 39).all fun t =>
      !decide (4 ≤ t) || !test 0 41 1 u 3 t || decide (u = 40 ∧ t = 38)) = true := by
    decide +kernel
  have hc := terminal hr (by omega : 3 ≤ s) hl h
  have hq := List.all_eq_true.mp (List.all_eq_true.mp htable r (by simp; omega)) v
    (List.mem_range.mpr (by omega))
  have : r = 40 ∧ v = 38 := by simpa [h',hs] using hq
  omega

theorem small_center {a b k : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) (hc : a+b+4 ≤ 42)
    (hd : a + b ≤ 28) (h : split a b = true) (hk : 2 ≤ k) (hl : k+1 < a)
    (ht : test 0 1 a (a-1) (a+b) k = true) :
    (a + b = 27 ∨ a + b = 28) ∧ k ≤ 8 := by
  have htab : [(12,15),(15,12),(14,14)].all (fun z => (List.range z.1).all fun u =>
      !decide (2 ≤ u ∧ u+1 < z.1) || !test 0 1 z.1 (z.1-1) (z.1+z.2) u ||
        decide (u ≤ 8)) = true := by decide +kernel
  have hg := gaps ha hb hc h
  have hm : (a,b) ∈ [(12,15),(15,12),(14,14)] := by simp; omega
  have hq := List.all_eq_true.mp (List.all_eq_true.mp htab _ hm) k
    (List.mem_range.mpr (by omega))
  exact ⟨by omega,by simpa [ht,hk,hl] using hq⟩

theorem overlap {u v w : ℕ} (hu : 3 ≤ u) (hu' : u ≤ 9) (hv : v = 28 ∨ v = 29)
    (hw : v < w) (hw' : w < 42) : test 0 w 1 v 2 u = false := by
  have htab : [28,29].all (fun a => (List.range 42).all fun b => (List.range 10).all fun c =>
      !decide (3 ≤ c ∧ a < b) || !test 0 b 1 a 2 c) = true := by decide +kernel
  have hx := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp htab v
    (by simpa using hv)) w (List.mem_range.mpr hw')) u (List.mem_range.mpr (by omega))
  simpa [hu,hw] using hx

end RankCompetition.NR01.Odd.FortyTwo
