module

public import RankCompetition.TR05.GroupRows

/-!
Assign simple terms to coefficient rows, with two distinguished
rows for the velocity and the base. A single free coordinate realizes
the velocity as a difference of two simple tensors.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Growth

variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}
    {I K Q : Type} {D : Type} [AddCommGroup D] [Module ℝ D]


variable {J : Type} [DecidableEq J]

structure Plan (I J : Type) where
  a : J
  b : J
  ne : a ≠ b
  place : I → J

def Plan.row (P : Plan I J) (H : Labels I) (j : J) := H.s.filter (fun i => P.place i = j)

theorem Plan.subset (P : Plan I J) (H : Labels I) (j : J) : P.row H j ⊆ H.s :=
  filter_subset _ _

theorem Plan.mem (P : Plan I J) (H : Labels I) (i : I) (hi : i ∈ H.s) (j : J) :
    i ∈ P.row H j ↔ P.place i = j := by simp [Plan.row,hi]

def Select (E : Chart K Q) (H : Labels I) (P : Plan I J) (y : I → K → ℝ) : Prop :=
  ∀ j, j ≠ P.b → ∃ l : (Q → ℝ) →ₗ[ℝ] ℝ,
    l (E.der (y H.b) (y H.a)) = (if j = P.a then 1 else 0) ∧
    l (E.val (y H.b)) = 0 ∧
    ∀ i ∈ H.s, l (E.val (y i)) = if i ∈ P.row H j then 1 else 0

variable (E : Chart K Q)

theorem one_motion (u : K) :
    E.val (Pi.single u 1) = E.val 0 + E.der 0 (Pi.single u 1) := by
  ext q
  by_cases h : 2 ≤ (E.mask q).card
  · obtain ⟨i,hi,he⟩ := exists_mem_ne (s:=E.mask q) h u
    have hv : E.val (Pi.single u 1) q = 0 :=
      prod_eq_zero hi (by simp [he])
    have h₁ : E.val 0 q = 0 := prod_eq_zero hi rfl
    simp [hv,h₁,Chart.der_apply,Chart.d_zero h]
  rcases (show (E.mask q).card = 0 ∨ (E.mask q).card = 1 by omega) with hq|hq
  · simp [Chart.val,Chart.m,Chart.der_apply,Chart.d,card_eq_zero.mp hq]
  obtain ⟨i,hi⟩ := card_eq_one.mp hq
  simp [Chart.val,Chart.m,Chart.der_apply,Chart.d,hi]

theorem two_injective (v : K → ℝ) (hv : ∃ i, v i ≠ 0) :
    Function.Injective (E.two 0 v) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨a,b⟩ hz
  have hb : b = 0 := by simpa [Chart.two] using congrFun hz E.pivot
  obtain ⟨i,hi⟩ := hv
  have ha : a = 0 := (mul_eq_zero.mp
    (show a * v i = 0 by simpa [Chart.two,hb] using congrFun hz (E.site i))).resolve_right hi
  rw [ha,hb]
  rfl

theorem select [Fintype Q] [Fintype J] [Nonempty K]
    (H : Labels I) (P : Plan I J) (hc : Fintype.card J ≤ Fintype.card Q) :
    ∃ y, Select E H P y := by
  let s := ({P.a,P.b} : Finset J)ᶜ
  let D : Labels J := ⟨P.a,P.b,s,P.ne,by simp [s],by simp [s]⟩
  obtain ⟨u⟩ := ‹Nonempty K›
  let v : K → ℝ := Pi.single u (1:ℝ)
  have ht : Function.Injective (E.two 0 v) := two_injective E v ⟨u,by simp [v]⟩
  obtain ⟨w,hw⟩ := free_points (s:=s) E.val E.spans ht (by
    simp only [finrank_prod,Module.finrank_self,finrank_pi,s,card_compl,card_pair P.ne]
    have he := card_le_univ ({P.a,P.b} : Finset J)
    rw [card_pair P.ne] at he
    omega)
  let z := Function.update (Function.update w P.a v) P.b 0
  have za : z D.a = v := by simp [z,D,P.ne]
  have zb : z D.b = 0 := by simp [z,D]
  have hr : E.Rows D z := by
    apply E.make_rows
    rw [za,zb]
    apply hw.congr
    intro i hi
    have ha : i ≠ P.a := ne_of_mem_of_not_mem hi D.ha
    have hb : i ≠ P.b := ne_of_mem_of_not_mem hi D.hb
    simp [z,ha,hb]
  let y (i : I) := if i = H.a then v else if i = H.b then 0 else z (P.place i)
  refine ⟨y,?_⟩
  intro j hj
  have ex : ∃ l : (Q → ℝ) →ₗ[ℝ] ℝ,
      l (E.der (z D.b) (z D.a)) = (if j = P.a then 1 else 0) ∧
      l (E.val (z D.b)) = 0 ∧
      ∀ i ∈ D.s, l (E.val (z i)) = if i = j then 1 else 0 := by
    by_cases h : j = P.a
    · obtain ⟨l,ha,hb,hz⟩ := hr.velocity
      refine ⟨l,by simp [h,ha],hb,?_⟩
      intro i hi
      have ht' : i ≠ P.a := ne_of_mem_of_not_mem hi D.ha
      simp [hz i hi,h,ht']
    simpa only [ite_eq_right h] using hr.simple j (by simp [D,s,h,hj])
  obtain ⟨l,ha,hb,hs⟩ := ex
  rw [za,zb] at ha
  rw [zb] at hb
  refine ⟨l,by simpa [y,H.ne.symm] using ha,by simpa [y,H.ne.symm] using hb,?_⟩
  intro i hi
  have ye : y i = z (P.place i) := by
    have h₁ : i ≠ H.a := ne_of_mem_of_not_mem hi H.ha
    have h₂ : i ≠ H.b := ne_of_mem_of_not_mem hi H.hb
    simp [y,h₁,h₂]
  simp only [ye,P.mem H i hi j]
  by_cases e : P.place i = P.a
  · change z P.a = v at za
    rw [e,za,show E.val v = E.val 0 + E.der 0 v from one_motion E u,map_add,hb,zero_add,ha]
    simp [eq_comm]
  by_cases f : P.place i = P.b
  · change z P.b = 0 at zb
    rw [f,zb,hb,ite_eq_right (Ne.symm hj)]
  exact hs _ (by simp [D,s,e,f])

end Growth
end RankCompetition.TR05.Group
