module

public import RankCompetition.TR05.RowLemmas

/-!
A finite row certificate implies injectivity of the mixed differential
on any smaller number of ordinary summands.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
open scoped Classical
namespace RankCompetition.TR05.Radix

variable {K Q I : Type} {h k : ℕ} {C : Chart K Q} {H : Labels I}

def Meets (C : Chart K Q) (e : Fin h ↪ K) (rows : List (List (Fin h))) : Prop :=
  ∀ s ∈ rows, 2 ≤ s.toFinset.card ∧ ∃ q, C.mask q = s.toFinset.map e

def Data (C : Chart K Q) (H : Labels I) (y z : I → K → ℝ) (t : I → ℝ) : Prop :=
  ∀ q, C.head H y z t q + (∑ i ∈ H.s, C.coeff y z t i q) = 0

theorem row_reduce {s : Finset (Fin h)} {e : Fin h ↪ K} {q : Q}
    (hs : 2 ≤ s.card) (hq : C.mask q = s.map e)
    {y z : I → K → ℝ} {t : I → ℝ}
    (hb : y H.b = 0) (ha : y H.a = 1) :
    C.head H y z t q =
      if s.card = 2 then ∑ j ∈ s, z H.b (e j) else 0 := by
  have hm : 2 ≤ (C.mask q).card := by simpa [hq] using hs
  rw [head,hb,ha]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Chart.val,m_zero hm,der_apply,d_zero hm,
    hess,mixed_zero hm,mul_zero,add_zero,zero_add]
  simp only [hq,card_map,sum_map]

theorem row_other {s : Finset (Fin h)} {e : Fin h ↪ K} {q : Q}
    (hq : C.mask q = s.map e)
    {y z : I → K → ℝ} {t : I → ℝ}
    (i : I) (hx : ∀ i', y i i' ≠ 0) :
    C.coeff y z t i q =
      (∏ j ∈ s, y i (e j)) * (t i + ∑ j ∈ s, z i (e j) / y i (e j)) := by
  simp only [coeff,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Chart.val,der_apply,log_line _ _ _ hx]
  simp only [m,hq,prod_map,sum_map]

theorem kill_high {x : Positions h k} {rows : List (List (Fin h))}
    (hr : Independent x rows) {e : Fin h ↪ K}
    (hm : Meets C e rows) (f : ↥H.s ↪ Fin k)
    {y z : I → K → ℝ} {t : I → ℝ}
    (hb : y H.b = 0) (ha : y H.a = 1)
    (ho : ∀ (i : ↥H.s) j, y i (e j) = (x (f i) j : ℝ))
    (hn : ∀ (i : ↥H.s) a, y i a ≠ 0)
    (hd : Data C H y z t) :
    (∀ j, z H.b (e j) = 0) ∧ ∀ i ∈ H.s, t i = 0 ∧ ∀ j, z i (e j) = 0 := by
  have he := restrict hr f (fun j => z H.b (e j)) (fun i => t i)
    (fun i j => z i (e j) / y i (e j)) (by
      intro s h
      obtain ⟨hs,q,hq⟩ := hm s h
      have hq' := hd q
      rw [row_reduce hs hq hb ha,sum_subtype H.s (fun _ => Iff.rfl)] at hq'
      refine Eq.trans ?_ hq'
      refine congrArg (fun w : ℝ => (if s.toFinset.card = 2 then
        ∑ j ∈ s.toFinset, z H.b (e j) else 0) + w) ?_
      refine sum_congr rfl fun i _ => ?_
      rw [row_other hq _ (hn i)]
      simp_rw [ho])
  obtain ⟨hb',ht,hz⟩ := he
  constructor
  · intro u
    exact congrFun hb' u
  intro i hi
  let a : ↥H.s := ⟨i,hi⟩
  refine ⟨congrFun ht a,?_⟩
  intro u
  exact (div_eq_zero_iff.mp (show z i (e u) / y i (e u) = 0 from
    congrFun (congrFun hz a) u)).resolve_right (hn a _)

theorem kill_low {y z : I → K → ℝ} {t : I → ℝ}
    (hd : Data C H y z t) (hb : z H.b = 0)
    (ho : ∀ i ∈ H.s, t i = 0 ∧ z i = 0) : t H.b = 0 ∧ z H.a = 0 := by
  have h (q : Q) : t H.b * C.val (y H.b) q + C.der (y H.b) (z H.a) q = 0 := by
    have he := hd q
    rw [sum_eq_zero (fun i hi => by simp [coeff,(ho i hi).1,(ho i hi).2])] at he
    simpa [head,hb] using he
  have ht : t H.b = 0 := by simpa using h C.pivot
  exact ⟨ht,funext fun j => by simpa [ht] using h (C.site j)⟩

end RankCompetition.TR05.Radix
