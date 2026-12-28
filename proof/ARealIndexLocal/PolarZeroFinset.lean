module

public import AIndexGeometry.Cylinder
public import ARealIndexLocal.PolarField
public import ARealIndexLocal.PolarCut

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open Set Finset unitInterval
open MultiplicationBudget.AIndexGeometry
noncomputable section

def polarPull (F : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) : ℂ :=
  ⟨(planeField F (polar q.1 q.2)).1,(planeField F (polar q.1 q.2)).2⟩

theorem polarPull_eq_zero (F : (ℝ × ℝ) → ℝ) (q : ℝ × ℝ) :
    polarPull F q=0 ↔ planeField F (polar q.1 q.2)=0 := by
  constructor
  · intro h
    exact Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)
  · intro h
    apply Complex.ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

theorem polar_zero_finset (F : (ℝ × ℝ) → ℝ) (a b θ : ℝ) (ha : 0<a) (_hab : a<b)
    (hfin : {p : ℝ × ℝ | a≤rad2 p ∧ rad2 p≤b ∧ planeField F p=0}.Finite)
    (hinner : ∀ t, planeField F (polar a t)≠0)
    (houter : ∀ t, planeField F (polar b t)≠0)
    (hseam : ∀ r>0, a≤r → r≤b → planeField F (polar r θ)≠0 ∧ planeField F (polar r (θ+2*Real.pi))≠0) :
    ∃ Z : Finset (ℝ × ℝ), (∀ q∈Z, a<q.1 ∧ q.1<b ∧ θ<q.2 ∧ q.2<θ+2*Real.pi) ∧
      ∀ q∈box a b θ (θ+2*Real.pi), polarPull F q=0 ↔ q∈Z := by
  let S := {q : ℝ × ℝ | q∈box a b θ (θ+2*Real.pi) ∧ polarPull F q=0}
  have hstrict (q : ℝ × ℝ) (hq : q∈S) : a<q.1 ∧ q.1<b ∧ θ<q.2 ∧ q.2<θ+2*Real.pi := by
    have hz := (polarPull_eq_zero F q).mp hq.2
    have hb := hq.1
    have hp : 0<q.1 := ha.trans_le hb.1
    refine ⟨lt_of_le_of_ne hb.1 ?_,lt_of_le_of_ne hb.2.1 ?_,lt_of_le_of_ne hb.2.2.1 ?_,lt_of_le_of_ne hb.2.2.2 ?_⟩
    · intro he; exact hinner q.2 (he.symm ▸ hz)
    · intro he; exact houter q.2 (he ▸ hz)
    · intro he; exact (hseam q.1 hp hb.1 hb.2.1).1 (he.symm ▸ hz)
    · intro he; exact (hseam q.1 hp hb.1 hb.2.1).2 (he ▸ hz)
  have him : (fun q : ℝ × ℝ => polar q.1 q.2) '' S ⊆ {p : ℝ × ℝ | a≤rad2 p ∧ rad2 p≤b ∧ planeField F p=0} := by
    rintro _ ⟨q,hq,rfl⟩
    change a≤rad2 (polar q.1 q.2) ∧ rad2 (polar q.1 q.2)≤b ∧ planeField F (polar q.1 q.2)=0
    rw [show rad2 (polar q.1 q.2)=q.1 from polar_rad _ _ (ha.trans_le hq.1.1).le]
    exact ⟨hq.1.1,hq.1.2.1,(polarPull_eq_zero F q).mp hq.2⟩
  have hsub : S ⊆ {q : ℝ × ℝ | 0<q.1 ∧ q.2∈Ioo θ (θ+2*Real.pi)} := fun q hq => ⟨ha.trans (hstrict q hq).1, (hstrict q hq).2.2⟩
  have hf : S.Finite := (hfin.subset him).of_finite_image ((polar_inj_open_cut θ).mono hsub)
  refine ⟨hf.toFinset,?_,?_⟩
  · intro q hq; exact hstrict q (hf.mem_toFinset.mp hq)
  · intro q hq; rw [hf.mem_toFinset]; exact ⟨fun hz => ⟨hq,hz⟩,fun hz => hz.2⟩
end
end MultiplicationBudget.ARealIndexLocal
