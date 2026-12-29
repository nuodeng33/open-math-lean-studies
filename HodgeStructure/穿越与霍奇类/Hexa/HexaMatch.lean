import HexaCentral
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

namespace HodgeSix

abbrev Hi := Fin 7 → Bool
abbrev Block := Hi × Bool

def odd (b : Block) : Bool :=
  xor (decide (Odd (Finset.univ.filter (fun i => b.1 i)).card)) b.2

def place (a : Mark) (b : Block) : Form :=
  asForm (if odd b then flip a else a)

def rawBlock (a : Mark) (b : Block) : Form :=
  if odd b then pull 2 (-2) (middle (scale (-6) (asForm a)))
  else scale (-6) (asForm a)

def rawRank (b : Block) : ℚ := if odd b then 12 else 3

theorem perBlock (a : Mark) (b : Block) :
    scale (1/rawRank b) (rawBlock a b) = scale (-2) (place a b) := by
  by_cases h : odd b = true
  · simp only [place,rawRank,rawBlock,ite_eq_left h, normalized]
    norm_num
  · simp only [place,rawRank,rawBlock,ite_eq_right h, direct]
    norm_num

theorem sizes : Fintype.card Hi = 128 ∧ Fintype.card Block = 256 := by
  have hh : Fintype.card Hi = 128 := by
    unfold Hi
    rw [Fintype.card_pi]
    norm_num
  exact ⟨hh,by rw [Fintype.card_prod,hh]; norm_num⟩

theorem opposite (b : Hi) : odd (b,true) = !(odd (b,false)) := by
  simp [odd]

theorem markFlip (a b : Mark) : pairing (flip a) (flip b) = pairing a b := by
  simp [pairing,flip]

theorem isometric (a d : Mark) (b : Block) :
    wedge (place a b) (place d b) = pairing a d := by
  unfold place
  split <;> rw [intersection]
  exact markFlip a d

theorem scale_cancel {a b : Form} {q : ℚ} (h : scale q a = scale q b) (hq : q ≠ 0) :
    a = b := by
  simp only [scale,Form.mk.injEq] at h
  rcases h with ⟨h1,h2,h3,h4,h5,h6⟩
  exact form_ext (mul_left_cancel₀ hq h1) (mul_left_cancel₀ hq h2) (mul_left_cancel₀ hq h3)
    (mul_left_cancel₀ hq h4) (mul_left_cancel₀ hq h5) (mul_left_cancel₀ hq h6)

theorem distinguish (a d : Mark) (b : Block)
    (h : place a b = place d b) : a = d := by
  unfold place at h
  have hx := coordinates _ _ h
  split at hx
  · have he := congrArg flip hx
    cases a; cases d; simpa only [flip,neg_neg] using he
  exact hx

theorem fullOutput (r : ℚ) (a : Mark) (b : Block) :
    scale r (scale (1/rawRank b) (rawBlock a b)) = scale (-2*r) (place a b) := by
  rw [perBlock,scale_scale,mul_comm r]

theorem fullInj (r : ℚ) (hr : 0 < r) (a d : Mark)
    (he : (fun b => scale r (scale (1/rawRank b) (rawBlock a b))) =
          (fun b => scale r (scale (1/rawRank b) (rawBlock d b)))) : a = d := by
  let b : Block := (fun _ => false, false)
  have h := congrFun he b
  rw [fullOutput, fullOutput] at h
  exact distinguish _ _ b (scale_cancel h (by linarith))

end HodgeSix
