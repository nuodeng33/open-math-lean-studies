module

public import AScalar.Absorb

/-! MEAN-PAIR §4. Unrestricted polynomial parameters for the centered ordered history. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

structure Frame where
  H : ℝ[X]
  hH : Centered 8 H
  d : ℝ
  e : ℝ
  a : ℝ
  b : ℝ
  s : ℝ
  μ : ℝ
  c : ℝ
  γ : ℝ
  ω : ℝ
  f : ℝ[X]
  g : ℝ[X]
  q : ℝ[X]
  w : ℝ[X]
  hf : f ∈ E
  hg : g ∈ addRow E H
  hq : q ∈ E
  hw : w ∈ addRow E H

def Frame.T (x : Frame) := x.H * quart x.d x.e
def Frame.F (x : Frame) := x.T + C x.s*x.H + x.f
def Frame.Y (x : Frame) := x.F * quart x.a x.b
def Frame.M (x : Frame) := x.Y + (C x.μ*x.T + x.g)
def Frame.B (x : Frame) := C x.c*x.T + C x.γ*x.H + x.q
def Frame.W (x : Frame) := C x.ω*x.T + x.w
def Frame.output (x : Frame) := x.M^2 - x.B^2 + x.W

variable {H D M Q S f g w p q F G : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


lemma hdF (hh : Centered 8 H) (hd : Centered 12 D) (hf : f ∈ E) (s : ℝ) :
    Centered 12 (D + C s*H + f) :=
  (hd.plus ((natDegree_C_mul_le ..).trans_lt
    (hh.toTop.cap.trans_lt (by decide)))).plus ((grow_E.cap _ hf).trans_lt (by decide))

lemma hdY (hf : Centered 12 F) (a b : ℝ) :
    Centered 16 (F*quart a b) := by
  refine ⟨hf.toTop.mul (quart_center a b).toTop,?_⟩
  exact (hf.toTop.second (quart_center a b).toTop (by decide) (by decide)).trans
    (by rw [hf.center,(quart_center a b).center,add_zero])

lemma FromE.frame (hp : FromE p) :
    ∃ α : ℝ, α ≠ 0 ∧ ∃ x : Frame, p = C α*x.output := by
  obtain ⟨dp,H,V,W,Y,hH,h₄,h₅,h₆,hy⟩ := hp
  obtain ⟨J,d,e,hJ,_,rfl⟩ := ordinary_four hH h₄
  have ht := mul_high hJ d e
  obtain ⟨s,f,a,b,hf,rfl⟩ := ordinary_five hJ ht h₅
  have hq := hdY (hdF hJ ht hf s) a b
  have cv : Cap (addRow (addRow E J) (J*quart d e)) 12 := (oct_cap hJ).add ht.toTop.cap
  obtain ⟨α,hα,P,hP,R,hR,S,hS,he⟩ :=
    last_readout (oldRow (oldRow oneE)) cv hq.toTop h₆ hy dp
  obtain ⟨g,hg,μ,rfl⟩ := splitRow hP
  obtain ⟨r,hr,c,rfl⟩ := splitRow hR
  obtain ⟨q,hq,γ,rfl⟩ := splitRow hr
  obtain ⟨w,hw,ω,rfl⟩ := splitRow hS
  refine ⟨α,hα,⟨J,hJ,d,e,a,b,s,μ,c,γ,ω,f,g,q,w,hf,hg,hq,hw⟩,?_⟩
  simp only [he,Frame.output,Frame.M,Frame.Y,Frame.F,Frame.B,Frame.W,Frame.T,smul_eq_C_mul]
  ring

theorem Path.frame (hp : Path p) :
    ∃ α t : ℝ, α ≠ 0 ∧ ∃ x : Frame, p = act α t x.output := by
  obtain ⟨t,ht⟩ := hp.center
  obtain ⟨α,hα,x,h⟩ := ht.frame
  refine ⟨α,-t,hα,x,?_⟩
  have e := congrArg (taylor (-t)) h
  rwa [taylor_taylor,neg_add_cancel,taylor_zero,taylor_mul,taylor_C,←smul_eq_C_mul] at e

end
end MultiplicationBudget.AScalar
