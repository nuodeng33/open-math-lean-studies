module

public import PairBReal.Drops

/-! PAIR-CHARTS. Equality of observable logarithmic drops determines the first five prefix coordinates. -/
@[expose] public section
namespace MultiplicationBudget.PairBReal
open Filter Topology Set ABCCommon Polynomial PairB PairPrefix
noncomputable section

variable {p : Base} {u v : Four} {y : Data}
  {f g G D : ℝ[X]} {a b c d e h j k : ℝ}

def oct6 (G D : ℝ[X]) := G.coeff 18-D.coeff 10
def oct5 (G D : ℝ[X]) := G.coeff 17-D.coeff 9
def oct3 (G D : ℝ[X]) := drop5 G 20-drop5 D 12+oct6 G D*oct5 G D

def enter (a b c d e w x y : ℝ) : Base :=
  ![a,b,c-2*a,d-2*b,e-a*d-b*c+2*a*b,w,x,y]

def pivot (G D : ℝ[X]) (w x y : ℝ) : Base :=
  enter (quartD G D) (quartE G D) (oct6 G D) (oct5 G D) (oct3 G D) w x y

lemma unpack (a b c d e w x y : ℝ) :
    (H (enter a b c d e w x y)).coeff 6 = c ∧
    (H (enter a b c d e w x y)).coeff 5 = d ∧
    (H (enter a b c d e w x y)).coeff 3 = e := by
  simp only [H_expansion,octTail,coeff_add,coeff_C_mul,coeff_X_pow]
  norm_num [enter]
  ring_nf

lemma pack (p : Base) :
    enter (p 0) (p 1) ((H p).coeff 6) ((H p).coeff 5) ((H p).coeff 3) (p 5) (p 6) (p 7) = p := by
  funext i
  simp only [H_expansion,octTail,coeff_add,coeff_C_mul,coeff_X_pow]
  fin_cases i <;> norm_num [enter]
  ring

structure Matches (G D : ℝ[X]) (p : Base) : Prop where
  g₂ : G.coeff 18 = (core p).coeff 18
  g₃ : G.coeff 17 = (core p).coeff 17
  g₅ : drop5 G 20 = drop5 (core p) 20
  d₂ : D.coeff 10 = (T p).coeff 10
  d₃ : D.coeff 9 = (T p).coeff 9
  d₅ : drop5 D 12 = drop5 (T p) 12

theorem Matches.known (h : Matches G D p) :
    HeadOK G D ∧ pivot G D (p 5) (p 6) (p 7) = p := by
  obtain ⟨ga,gb,gc⟩ := core_drops p
  obtain ⟨da,db,dc⟩ := pivot_drops p
  have hd : quartD G D = p 0 := by rw [quartD,h.d₂,h.g₂,ga,da];ring
  have he : quartE G D = p 1 := by rw [quartE,h.d₃,h.g₃,gb,db];ring
  have h₆ : oct6 G D = (H p).coeff 6 := by rw [oct6,h.g₂,h.d₂,ga];ring
  have h₅ : oct5 G D = (H p).coeff 5 := by rw [oct5,h.g₃,h.d₃,gb];ring
  have h₃ : oct3 G D = (H p).coeff 3 := by
    rw [oct3,h.g₅,h.d₅,gc,h₆,h₅]
    norm_num [drop5]
  constructor
  · rw [HeadOK,h.d₅,h.g₅,gc,dc,hd,he];ring
  rw [pivot,hd,he,h₆,h₅,h₃,pack]

theorem pivot_matches (h : HeadOK G D) (w x y : ℝ) :
    Matches G D (pivot G D w x y) := by
  let p := pivot G D w x y
  have hn : p 0 = quartD G D := rfl
  have hk : p 1 = quartE G D := rfl
  obtain ⟨ga,gb,gc⟩ := core_drops p
  obtain ⟨da,db,dc⟩ := pivot_drops p
  obtain ⟨ha,hb,hc⟩ : (H p).coeff 6 = oct6 G D ∧
      (H p).coeff 5 = oct5 G D ∧ (H p).coeff 3 = oct3 G D := unpack ..
  have hg : drop5 (H p) 8 = drop5 G 20-drop5 D 12 := by
    change (H p).coeff 3-(H p).coeff 6*(H p).coeff 5 = _
    rw [ha,hb,hc,oct3];ring
  change Matches G D p
  constructor
  · rw [ga,da,ha,hn,oct6,quartD];ring
  · rw [gb,db,hb,hk,oct5,quartE];ring
  · rw [gc,dc,hg,hn,hk]
    unfold HeadOK at h
    linarith only [h]
  · rw [da,ha,hn,oct6,quartD];ring
  · rw [db,hb,hk,oct5,quartE];ring
  rw [dc,hg,hn,hk]
  unfold HeadOK at h
  linarith only [h]

end
end MultiplicationBudget.PairBReal
