module

public import StructureCompetition.BinaryMode.SkewSet

/-! Greedy selection of the required number of complete planes, with no assumption on ties or zeros. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {n d : ℕ} {K : Vec n →L[ℝ] Vec n}

theorem cons_ortho {x : Vec n} {u : Fin d → Vec n} (hx : ‖x‖=1)
    (hu : Orthonormal ℝ u) (ho : ∀ i, ⟪u i,x⟫=0) : Orthonormal ℝ (Fin.cons x u) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ i => simpa using hu.1 i
  intro i j hij
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (hij rfl).elim
  · simp only [Fin.cons_zero,Fin.cons_succ]
    rw [real_inner_comm,ho]
  · simp only [Fin.cons_zero,Fin.cons_succ,ho]
  · simp only [Fin.cons_succ]
    exact hu.2 (fun e => hij (congrArg Fin.succ e))

theorem SkewSet.expand (P : SkewSet K d) (hk : Alternating K) (hd : 2*(d+1)≤n) :
    Nonempty (SkewSet K (d+1)) := by
  let J : P.rest →L[ℝ] P.rest := (K.comp P.rest.subtypeL).codRestrict P.rest
    (fun x => P.stays hk x x.property)
  have hr : 2≤finrank ℝ P.rest := by have := P.rest_rank;omega
  obtain ⟨u,v,hu,hv,ho,ku,kv,hs⟩ := skew_plane (K := J) hr (fun x y => skew_of_alt hk x y)
  obtain ⟨huu,hvu⟩ := (P.rest_iff _).mp u.property
  obtain ⟨huv,hvv⟩ := (P.rest_iff _).mp v.property
  have hle : ‖J u‖ ≤ P.τ := (P.residual u huu hvu).trans_eq
    (by rw [show ‖(u : Vec n)‖=1 from hu,mul_one])
  refine ⟨⟨Fin.cons (u : Vec n) P.u,Fin.cons (v : Vec n) P.v,Fin.cons ‖J u‖ P.s,
    ‖J u‖,norm_nonneg _,hle.trans P.upper,?_,?_,fun _ => ⟨0,rfl⟩,
    cons_ortho hu P.hu huu,cons_ortho hv P.hv hvv,?_,?_,?_,?_⟩⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact le_rfl
    | succ i => simpa using hle.trans (P.lower i)
  · intro i
    cases i using Fin.cases with
    | zero => exact hle.trans P.upper
    | succ i => simpa using P.bound i
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [Fin.cons_zero,Fin.cons_succ]
    · exact ho
    · rw [real_inner_comm,hvu]
    · exact huv _
    · exact P.ho _ _
  · intro i
    cases i using Fin.cases with
    | zero => exact congrArg Subtype.val ku
    | succ i => simpa using P.ku i
  · intro i
    cases i using Fin.cases with
    | zero => exact congrArg Subtype.val kv
    | succ i => simpa using P.kv i
  intro x a b
  have hx : x ∈ P.rest := (P.rest_iff x).mpr
    ⟨fun i => by simpa using a i.succ,fun i => by simpa using b i.succ⟩
  exact hs ⟨x,hx⟩

theorem select_planes (hk : Alternating K) (hb : ∀ x, ‖K x‖≤‖x‖) (hd : 2*d≤n) :
    Nonempty (SkewSet K d) := by
  induction d with
  | zero =>
    have h : Orthonormal ℝ (fun _ : Fin 0 => (0:Vec n)) :=
      ⟨fun i => Fin.elim0 i,fun {i} => Fin.elim0 i⟩
    exact ⟨⟨fun _ => 0,fun _ => 0,fun _ => 0,1,zero_le_one,le_rfl,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun a => (lt_irrefl _ a).elim,h,h,fun i => Fin.elim0 i,
      fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun x _ _ => by rw [one_mul];exact hb x⟩⟩
  | succ d ih =>
    obtain ⟨P⟩ := ih (by omega)
    exact P.expand hk hd

theorem SkewSet.last_line (P : SkewSet K d) (hk : Alternating K) (hd : n=2*d+1)
    (x : Vec n) (hx : x ∈ P.rest) : K x=0 := by
  have hr : finrank ℝ P.rest=1 := by have := P.rest_rank;omega
  by_cases hz : x=0
  · rw [hz,map_zero]
  by_contra hne
  let a : P.rest := ⟨x,hx⟩
  let b : P.rest := ⟨K x,P.stays hk _ hx⟩
  have ha : a≠0 := fun e => hz (congrArg Subtype.val e)
  have hb : b≠0 := fun e => hne (congrArg Subtype.val e)
  have ho : ⟪‖a‖⁻¹ • a,‖b‖⁻¹ • b⟫=0 := by
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm,show ⟪b,a⟫=0 from hk x,
      mul_zero,mul_zero]
  have h₁ : Orthonormal ℝ (fun _ : Fin 1 => ‖a‖⁻¹ • a) :=
    ⟨fun _ => normalized ha,fun {i j} h => (h (Subsingleton.elim i j)).elim⟩
  have h₂ : Orthonormal ℝ (fun _ : Fin 1 => ‖b‖⁻¹ • b) :=
    ⟨fun _ => normalized hb,fun {i j} h => (h (Subsingleton.elim i j)).elim⟩
  have hr' := outside_rank (perpendicular_union h₁ h₂ (fun _ _ => ho))
  rw [Fintype.card_sum,Fintype.card_fin,hr] at hr'
  omega

end
end StructureCompetition.BinaryMode
