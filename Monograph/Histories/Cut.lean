module

public import Histories.Catalogue

/-! The first step without growth, or a final overshoot. The preceding maximum is witnessed by a real register. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic
noncomputable section


variable {V W U : State} {h k : History} {f g p : Poly} {ds : Degrees} {bs : List Poly}

/-- A step of nonincreasing height, or an unused final product. The prefix
and suffix are the original subprograms, with all labels unchanged. -/
def Cut (V : State) (h : History) (p : Poly) : Prop :=
  ∃ (l r : History) (U : State) (f g : Poly),
    h = l ++ (f.natDegree,g.natDegree)::r ∧ Walk V l U ∧
    f ∈ U ∧ g ∈ U ∧ f.natDegree ≤ g.natDegree ∧ Reaches (extend U (f*g)) r p ∧
    ((∃ z ∈ U, f.natDegree+g.natDegree ≤ natDegree z) ∨ (r=[] ∧ p∈U))

theorem Cut.prepend (cf : Cut (extend V (f*g)) h p) (hf : f∈V) (hg : g∈V)
    (ord : f.natDegree ≤ g.natDegree) :
    Cut V ((f.natDegree,g.natDegree)::h) p := by
  obtain ⟨l,r,U,x,y,rfl,left,hx,hy,hi,tail,last⟩ := cf
  exact ⟨_::l,r,U,x,y,rfl,.cons hf hg ord left,hx,hy,hi,tail,last⟩

theorem degree_sum (f g : Poly) (hf : 0 < f.natDegree) (hg : 0 < g.natDegree) :
    (f*g).natDegree = f.natDegree+g.natDegree :=
  natDegree_mul (fun e => by rw [e,natDegree_zero] at hf; omega)
    (fun e => by rw [e,natDegree_zero] at hg; omega)

theorem chosen_extension (c : Compatible bs ds) (inc : V ≤ spanList bs)
    (hf : f ∈ V) (hg : g ∈ V) (gr : Growing ds f.natDegree g.natDegree) :
    ∃ bs', Compatible bs' (extendDegrees ds f.natDegree g.natDegree) ∧
      extend V (f*g) ≤ spanList bs' := by
  obtain ⟨x,y,xs,_,ef⟩ := factor_at_degree c (inc hf) rfl gr.1
  obtain ⟨z,t,ys,_,eg⟩ := factor_at_degree c (inc hg) rfl (gr.1.trans_le gr.2.1)
  exact ⟨_,compatible_product c gr xs ys,(sup_le_sup_right inc _).trans
    (include_product (slot_valid c gr.2.2.1) (slot_valid c gr.2.2.2.1) x y z t xs ys ef eg)⟩

private theorem overshoot_last {n d : ℕ} (lim : 2^(n+1)*d ≤ 64) (big : 32 < 2*d) :
    n=0 := by
  by_contra hk
  have two : 2 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤n by omega)
  rw [pow_succ,mul_assoc] at lim
  have := (Nat.mul_le_mul_right (2*d) two).trans lim
  omega

theorem Walk.inspect (run : Walk V h W) (hp : p∈W) (deg : p.natDegree=32)
    (c : Compatible bs ds) (inc : V ≤ spanList bs) (peakMem : ∃ z ∈ V, natDegree z=peak ds)
    (lim : 2^h.length*peak ds ≤ 64) (ceiling : peak ds ≤ 32) :
    (Strict ds h ∧ terminal ds h=32) ∨ Cut V h p := by
  induction run generalizing bs ds with
  | nil =>
    have hl : p.natDegree ≤ peak ds := c.span_degree_le (inc hp)
    exact .inl ⟨trivial,show peak ds=32 by omega⟩
  | @cons V W h f g hf hg ord rest ih =>
    have hv : Bound V (peak ds) := fun _ hx => c.span_degree_le (inc hx)
    have left := hv _ hf
    have right := hv _ hg
    have pr : Reaches (extend V (f*g)) h p := ⟨W,rest,hp⟩
    rcases le_or_gt (f.natDegree+g.natDegree) (peak ds) with small|grow
    · obtain ⟨z,hz,eq⟩ := peakMem
      exact .inr ⟨[],h,V,f,g,rfl,.nil _,hf,hg,ord,pr,.inl ⟨z,hz,small.trans_eq eq.symm⟩⟩
    have pos : 0 < f.natDegree := by omega
    have dm := degree_sum f g pos (pos.trans_le ord)
    rw [List.length_cons] at lim
    rcases le_or_gt (f.natDegree+g.natDegree) 32 with bounded|high
    · have gr : Growing ds f.natDegree g.natDegree :=
        ⟨pos,ord,c.span_degree_mem (inc hf),c.span_degree_mem (inc hg),grow⟩
      obtain ⟨bs',c',inc'⟩ := chosen_extension c inc hf hg gr
      have lim' : 2^h.length*peak (extendDegrees ds f.natDegree g.natDegree) ≤ 64 := by
        rw [peak_next]
        rw [pow_succ,mul_assoc] at lim
        exact (Nat.mul_le_mul_left _ (show f.natDegree+g.natDegree ≤ 2*peak ds by omega)).trans lim
      have mem : f*g ∈ extend V (f*g) :=
        Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      rcases ih hp c' inc' ⟨f*g,mem,dm.trans (peak_next ..).symm⟩ lim'
          ((peak_next ..).trans_le bounded) with ⟨st,en⟩|cut
      · exact .inl ⟨⟨gr,st⟩,en⟩
      · exact .inr (cut.prepend hf hg ord)
    · have len := overshoot_last lim (by omega)
      obtain rfl := List.length_eq_zero_iff.mp len
      obtain rfl := walk_nil_iff.mp rest
      have low : p∈V := small_factor hv (by omega : peak ds < (f*g).natDegree) hp (by omega)
      exact .inr ⟨[],[],V,f,g,rfl,.nil _,hf,hg,ord,pr,.inr ⟨rfl,low⟩⟩

theorem inspect (pr : Tagged h p) (len : h.length=6) :
    h ∈ catalogue ∨ Cut (inputs ℝ) h p := by
  obtain ⟨⟨W,run,hp⟩,deg⟩ := pr
  rw [catalogue_iff]
  have inspect := run.inspect hp deg compatible_start inputs_le
    ⟨X,head_input_mem,by simp [peak]⟩ (by rw [len]; decide) (by decide)
  exact inspect.imp_left (fun hs => ⟨len,hs⟩)
  where
    head_input_mem : (X : Poly) ∈ inputs ℝ := Submodule.subset_span (by simp)

end
end MultiplicationBudget.Histories
