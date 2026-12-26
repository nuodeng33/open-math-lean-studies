import SixTauGraphSemantics
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def GraphOp.parentsBefore (i:ℕ) : GraphOp→Prop
  | .input _ | .const _ _ => True
  | .add j k => j < i ∧ k < i
  | .sub j k => j < i ∧ k < i
  | .mul j k => j < i ∧ k < i

instance (i:ℕ) (op:GraphOp) : Decidable (op.parentsBefore i) := by
  cases op <;> unfold GraphOp.parentsBefore <;> infer_instance

def GraphTopological (g:Array GraphOp):Prop :=
  ∀ i:Fin g.size,(g[i.val]'i.isLt).parentsBefore i.val

instance (g:Array GraphOp) : Decidable (GraphTopological g) := by
  unfold GraphTopological
  infer_instance

def evalGraphReal (g:Array GraphOp) (x:ℕ→ℝ) (i:ℕ) : ℝ :=
  match g[i]? with
  | some (.input j)=>x j
  | some (.const a b)=>(a:ℝ)/(b:ℝ)
  | some (.add j k)=>if _hj : j < i then if _hk : k < i then evalGraphReal g x j+evalGraphReal g x k else 0 else 0
  | some (.sub j k)=>if _hj : j < i then if _hk : k < i then evalGraphReal g x j-evalGraphReal g x k else 0 else 0
  | some (.mul j k)=>if _hj : j < i then if _hk : k < i then evalGraphReal g x j*evalGraphReal g x k else 0 else 0
  | none=>0
termination_by i

theorem evalGraphReal_realizes (g:Array GraphOp) (x:ℕ→ℝ) (h:GraphTopological g) :
    GraphRealizes g x (evalGraphReal g x) := by
  intro i op hi
  obtain ⟨hil,hop⟩:=Array.getElem?_eq_some_iff.mp hi
  have ht:=h ⟨i,hil⟩
  change (g[i]'hil).parentsBefore i at ht
  rw [hop] at ht
  rw [evalGraphReal,hi]
  cases op <;> simp_all [graphOpReal,GraphOp.parentsBefore]

theorem sixTau_topological : GraphTopological sixTauOps := by decide +kernel

theorem sixTau_realizes (x:ℕ→ℝ) : GraphRealizes sixTauOps x (evalGraphReal sixTauOps x) :=
  evalGraphReal_realizes _ _ sixTau_topological

#print axioms evalGraphReal_realizes
#print axioms sixTau_topological
end
end ChapterSixVolume
