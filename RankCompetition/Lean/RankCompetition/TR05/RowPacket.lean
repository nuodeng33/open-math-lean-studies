import RankCompetition.TR05.Ranked
import RankCompetition.TR05.GroupFormula

/-!
The certified equations concern the directional derivative of the actual
Segre sum in the pivot coordinates. No surrogate tensor norm is used.
-/

set_option autoImplicit false
noncomputable section
open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Radix
namespace RankCompetition.TR05.Pair.Block

variable {d r : ℕ} {n : Fin d → ℕ} {p : Entry n} {a b : Fin r}

theorem zero_packet (hab : a ≠ b) (w v : Space p r)
    (hb : amps w b = 0) (hs : ∀ i ∈ ordinary a b, amps w i = 1)
    (hv : ∀ e, HasDerivAt (fun s : ℝ => boundary a b (w + s • v) e) 0 0) :
    Data (chart p univ) (labels a b hab) (read univ w) (read univ v) (amps v) := by
  let S : Finset (Fin d) := univ
  let E := chart p S
  let C := chart p Sᶜ
  let H := labels a b hab
  have hu := E.silent C H (read S w) (read S v) (read Sᶜ w) (read Sᶜ v)
    (amps w) (amps v) hb hs (by
      intro l q
      have h := hv (join S l q)
      simp_rw [formula S hab] at h
      exact h)
  intro l
  have h := congrFun (hu l) C.pivot
  simpa only [Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    Chart.der_pivot,Chart.val_pivot,Chart.hess_pivot,mul_zero,mul_one,
    sum_const_zero,add_zero] using h

theorem univoque {v : Space p r}
    (ht : v (time p a) = 0)
    (hh : read univ v a = 0 ∧ read univ v b = 0 ∧ amps v b = 0)
    (ho : ∀ i ∈ ordinary a b, amps v i = 0 ∧ read univ v i = 0) : v = 0 := by
  have he (i : Fin r) : amps v i = 0 ∧ read univ v i = 0 := by
    by_cases h : i = a
    · subst i;exact ⟨ht,hh.1⟩
    by_cases e : i = b
    · subst i;exact ⟨hh.2.2,hh.2.1⟩
    exact ho i (by simp [ordinary,h,e])
  ext ⟨i,o⟩
  cases o with
  | none => exact (he i).1
  | some a =>
    obtain ⟨j,k⟩ := a
    exact congrFun (he i).2 ⟨⟨j,mem_univ _⟩,k⟩

variable {D k : ℕ} {m : Fin D → ℕ}

theorem certified_test (hd : 3 ≤ d) (hn : ∀ i, 2 ≤ n i)
    (hr : 2 ≤ r) (hk : r ≤ k + 2) (hw : Ranked m k)
    (f : Fin D ↪ Fin d) (he : ∀ i, m i ≤ n (f i)) :
    ∃ (p : Entry n) (a b : Fin r) (x : Space p r),
      a ≠ b ∧ x (time p a) = 0 ∧ Test a b x := by
  let p : Entry n := fun j => ⟨0,by have := hn j;omega⟩
  let a : Fin r := ⟨0,by omega⟩
  let b : Fin r := ⟨1,hr⟩
  have hab : a ≠ b := by simp [a,b]
  let H := labels a b hab
  have h : 2 + H.s.card = r := ord_card hab
  obtain ⟨y,hy⟩ := hw.realize p H f he (by omega)
    (has_coord p univ hn ⟨⟨0,by omega⟩,mem_univ _⟩)
  let t (i : Fin r) : ℝ := if i ∈ ordinary a b then 1 else 0
  let w := pack univ p y 0 t
  refine ⟨p,a,b,w,hab,?_,?_⟩
  · change t a = 0
    simp [t,ordinary]
  · intro v ht hv
    have hh := zero_packet hab w v
      (by simp [w,t,ordinary]) (by intro i hi; simp [w,t,hi]) hv
    rw [show read univ w = y from read_pack ..] at hh
    obtain ⟨hp,ho⟩ := hy _ _ hh
    exact univoque ht hp ho

end RankCompetition.TR05.Pair.Block
