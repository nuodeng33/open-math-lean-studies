import KSFullRows

namespace KSFull
open NineTable Finset

abbrev X := R → Vec4
abbrev W := X × X
abbrev Pairing (V : Type) := V → V → ℤ
abbrev Four (V : Type) := V → V → V → V → ℤ

def linearRow (r : Row) (x : X) : Vec4 :=
  ⟨∑ i, r i * (x i).a, ∑ i, r i * (x i).b, ∑ i, r i * (x i).c, ∑ i, r i * (x i).d⟩

def vol (r : Row) (a b c d : X) :=
  det (linearRow r a) (linearRow r b) (linearRow r c) (linearRow r d)

def fourth (xs : List Row) (a b c d : X) :=
  (xs.map fun v => vol v a b c d).sum

def synth (f : R → R → R → R → ℤ) (a b c d : X) :=
  ∑ i, ∑ j, ∑ k, ∑ l, f i j k l * det (a i) (b j) (c k) (d l)

/-- The three pair partitions of the real row indices. -/
def pairing4 (a b c d : X) :=
  ∑ i, ∑ j, (det (a i) (b i) (c j) (d j)
              + det (a i) (b j) (c i) (d j) + det (a i) (b j) (c j) (d i))

set_option maxHeartbeats 1800000

theorem slot_a (r : Row) (a : X) (b c d : Vec4) :
    det (linearRow r a) b c d = ∑ i, r i * det (a i) b c d := by
  simp only [linearRow,det,Fin.sum_univ_succ,Fin.sum_univ_zero]
  ring

theorem slot_b (r : Row) (b : X) (a c d : Vec4) :
    det a (linearRow r b) c d = ∑ i, r i * det a (b i) c d := by
  simp only [linearRow,det,Fin.sum_univ_succ,Fin.sum_univ_zero]
  ring

theorem slot_c (r : Row) (c : X) (a b d : Vec4) :
    det a b (linearRow r c) d = ∑ i, r i * det a b (c i) d := by
  simp only [linearRow,det,Fin.sum_univ_succ,Fin.sum_univ_zero]
  ring

theorem slot_d (r : Row) (d : X) (a b c : Vec4) :
    det a b c (linearRow r d) = ∑ i, r i * det a b c (d i) := by
  simp only [linearRow,det,Fin.sum_univ_succ,Fin.sum_univ_zero]
  ring

theorem volumeUnfold (v : Row) (a b c d : X) :
    vol v a b c d = synth (fun i j k l => v i * v j * v k * v l) a b c d := by
  rw [vol, slot_a]
  simp only [slot_b, mul_sum]
  simp only [slot_c, mul_sum]
  simp only [slot_d, mul_sum, synth, mul_assoc]

theorem fourthUnfold (xs : List Row) (a b c d : X) :
    fourth xs a b c d = synth (pureMoment xs) a b c d := by
  induction xs with
  | nil => simp [fourth,synth,pureMoment]
  | cons v xs ih =>
    rw [show fourth (v::xs) a b c d = vol v a b c d + fourth xs a b c d by simp [fourth]]
    rw [ih,volumeUnfold]
    simp only [synth,pureMoment,List.map_cons,List.sum_cons,add_mul,sum_add_distrib]

theorem evaluateW4 (w : ℤ) (a b c d : X) :
    synth (fun i j k l => w * W4 i j k l) a b c d = w * pairing4 a b c d := by
  have dx (i : R) (f : R → ℤ) :
      (∑ j, delta i j * f j) = f i := by simp [delta,ite_mul]
  simp only [synth,W4,mul_add,add_mul,sum_add_distrib,mul_assoc,← mul_sum,dx]
  simp only [pairing4,sum_add_distrib,mul_add]

end KSFull
