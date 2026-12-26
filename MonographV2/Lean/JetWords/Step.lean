import JetWords.Calibration
import SixTauGraphSemanticsBase

namespace JetWords
open ChapterSixVolume
noncomputable section

variable {m : Layout}

def Represents (s : State) (v : X m → ℝ) (u : Fin m.k → ℝ) (y : ℕ → ℝ) : Prop :=
  ∀ j, j < s.count → ∃ x : Jet m, s.atIndex j = x.encode ∧ x.Good ∧
    x.Before s.count ∧ x.value v u = (scale:ℝ)*y j

def Responds (p : Packed) (i : ℕ) (v : X m → ℝ) (u : Fin m.k → ℝ) (z : ℝ) : Prop :=
  ∃ x : Jet m, p = x.encode ∧ x.Before (i+1) ∧
    ∃ u' : Fin m.k → ℝ, UnitBox u' ∧ Extends i u u' ∧ x.value v u' = (scale:ℝ)*z

theorem value_response (hv : m.valid = true) {s : State} (hs : s.count < m.k)
    {v : X m → ℝ} {u : Fin m.k → ℝ} (hv' : UnitBox v) (hu : UnitBox u)
    {y : ℕ → ℝ} (old : Represents s v u y) (data : Array Input) (x : ℕ → ℝ)
    (op : GraphOp) (hr : validOp s.count op = true)
    (hi : ∀ j, op = .input j → Within (data.getD j default) v (x j)) :
    Responds (opValue m data s op) s.count v u (graphOpReal x y op) := by
  let i : Fin m.k := ⟨s.count,hs⟩
  cases op with
  | input j =>
    let z := data.getD j default
    exact ⟨inputJet i z.center (z.linear m),input_pack z i,input_before _ _ _,
      input_sound z i hu (hi j rfl)⟩
  | const a b =>
    rw [validOp,decide_eq_true_eq] at hr
    exact ⟨inputJet i (a*scale/b) (fun _ => 0),const_pack i _,input_before _ _ _,
      const_sound i hu v a b hr⟩
  | add j k =>
    simp only [validOp,decide_eq_true_eq] at hr
    obtain ⟨a,ea,ga,sa,va⟩ := old j hr.1
    obtain ⟨b,eb,gb,sb,vb⟩ := old k hr.2
    rw [opValue,ea,eb,graphOpReal]
    refine ⟨addJet a b,plus_exact hv ga gb,plus_support _ _ sa sb,
      u,hu,fun _ _ => rfl,?_⟩
    rw [value_plus,va,vb,mul_add]
  | sub j k =>
    simp only [validOp,decide_eq_true_eq] at hr
    obtain ⟨a,ea,ga,sa,va⟩ := old j hr.1
    obtain ⟨b,eb,gb,sb,vb⟩ := old k hr.2
    rw [opValue,ea,eb,graphOpReal]
    refine ⟨subJet a b,minus_exact hv ga gb,minus_support _ _ sa sb,
      u,hu,fun _ _ => rfl,?_⟩
    rw [value_minus,va,vb,mul_sub]
  | mul j k =>
    simp only [validOp,decide_eq_true_eq] at hr
    obtain ⟨a,ea,ga,sa,va⟩ := old j hr.1
    obtain ⟨b,eb,gb,sb,vb⟩ := old k hr.2
    rw [opValue,ea,eb,graphOpReal]
    obtain ⟨h₁,h₂⟩ := product_sound a b i sa sb hv' hu va vb
    exact ⟨mulJet i a b,times_exact hv ga gb i,h₁,h₂⟩

theorem next_response {s : State} {v : X m → ℝ} {u : Fin m.k → ℝ}
    {y : ℕ → ℝ} (old : Represents s v u y) (data : Array Input)
    (op : GraphOp) (resp : Responds (opValue m data s op) s.count v u (y s.count))
    (hb : (opValue m data s op).bounded = true) :
    ∃ u' : Fin m.k → ℝ, UnitBox u' ∧ Represents (pushNode m data s op) v u' y := by
  obtain ⟨z,hz,hp,u',hu',ha,he⟩ := resp
  refine ⟨u',hu',?_⟩
  intro j hj
  change j < s.count+1 at hj
  by_cases h : j = s.count
  · subst j
    rw [hz,encode_bounded] at hb
    refine ⟨z,?_,hb,hp,he⟩
    simpa [State.atIndex,pushNode] using hz
  · have hl : j < s.count := by omega
    obtain ⟨t,ht,hg,hs,hval⟩ := old j hl
    refine ⟨t,?_,hg,fun k hk => hs k (by change s.count+1 ≤ k.val at hk; omega),
      (hs.value_eq v ha).trans hval⟩
    simp only [State.atIndex,pushNode, show s.count+1-(j+1) = s.count-(j+1)+1 by omega]
    exact ht

end
end JetWords
