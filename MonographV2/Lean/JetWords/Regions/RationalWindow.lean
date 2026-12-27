import JetWords.Regions.Link12
import JetWords.Regions.Link09

-- SevenCentralWindowRational.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

structure SevenRectQ where
  dlo:ℚ
  dhi:ℚ
  plo:ℚ
  phi:ℚ
  slo:ℚ
  shi:ℚ
  deriving Inhabited

def sevenRectsQ:Fin 10→SevenRectQ:=![
  ⟨-159/100,-40/100,-1,1,20000/100000,30366/100000⟩,
  ⟨-40/100,30/100,-1,1,22894/100000,32075/100000⟩,
  ⟨30/100,55/100,-1,1,25198/100000,33322/100000⟩,
  ⟨55/100,95/100,-1,0,25713/100000,34760/100000⟩,
  ⟨55/100,95/100,0,1,25713/100000,34760/100000⟩,
  ⟨95/100,125/100,-1,-28/100,16134/100000,22572/100000⟩,
  ⟨95/100,125/100,-28/100,-5/100,28439/100000,35569/100000⟩,
  ⟨95/100,125/100,-5/100,1,19574/100000,24933/100000⟩,
  ⟨125/100,159/100,-1,-5/100,14422/100000,20801/100000⟩,
  ⟨125/100,159/100,-5/100,1,17100/100000,23513/100000⟩]

def SevenRectQ.real (q:SevenRectQ):SevenRect:=⟨q.dlo,q.dhi,q.plo,q.phi,q.slo,q.shi⟩

theorem sevenRectsQ_cast (i:Fin 10):(sevenRectsQ i).real=rects i:=by
  fin_cases i <;> norm_num [sevenRectsQ,SevenRectQ.real,rects]

theorem sevenCentralRatCast_max (a b:ℚ):((max a b:ℚ):ℝ)=max (a:ℝ) (b:ℝ):=by
  rcases le_total a b with h|h
  · have hr:(a:ℝ)≤(b:ℝ):=by exact_mod_cast h
    rw [max_eq_right h,max_eq_right hr]
  · have hr:(b:ℝ)≤(a:ℝ):=by exact_mod_cast h
    rw [max_eq_left h,max_eq_left hr]

def sevenWindowFourLoQ (a b c d:ℚ):ℚ:=min (min (a*c) (a*d)) (min (b*c) (b*d))
def sevenWindowFourHiQ (a b c d:ℚ):ℚ:=max (max (a*c) (a*d)) (max (b*c) (b*d))
def sevenWindowRhoLoQ (R:SevenRectQ) (s0 s1:ℚ):ℚ:=
  sevenWindowFourLoQ (-R.dhi/22) (-R.dlo/22) (s0^2) (s1^2)
def sevenWindowRhoHiQ (R:SevenRectQ) (s0 s1:ℚ):ℚ:=
  sevenWindowFourHiQ (-R.dhi/22) (-R.dlo/22) (s0^2) (s1^2)
def sevenWindowRaw40LoQ (R:SevenRectQ) (s0 s1:ℚ):ℚ:=
  sevenWindowFourLoQ R.plo R.phi ((159/100:ℚ)^2*s0^4) ((159/100:ℚ)^2*s1^4)
def sevenWindowRaw40HiQ (R:SevenRectQ) (s0 s1:ℚ):ℚ:=
  sevenWindowFourHiQ R.plo R.phi ((159/100:ℚ)^2*s0^4) ((159/100:ℚ)^2*s1^4)
def sevenWindowHQ (R:SevenRectQ) (s0 s1 r:ℚ):ℚ:=
  max |sevenWindowRhoLoQ R s0 s1-r| |sevenWindowRhoHiQ R s0 s1-r|
def sevenWindowRQ (R:SevenRectQ):ℚ:=
  (sevenWindowRhoLoQ R R.slo R.shi+sevenWindowRhoHiQ R R.slo R.shi)/2

theorem sevenWindowRhoLoQ_cast (R:SevenRectQ) (s0 s1:ℚ):
    (sevenWindowRhoLoQ R s0 s1:ℝ)=sevenWindowRhoLo R.real s0 s1:=by
  norm_num [sevenWindowRhoLoQ,sevenWindowRhoLo,sevenWindowFourLoQ,sevenWindowFourLo,
    SevenRectQ.real,sevenCentralRatCast_min,Rat.cast_mul,Rat.cast_div,Rat.cast_neg,Rat.cast_pow]
theorem sevenWindowRhoHiQ_cast (R:SevenRectQ) (s0 s1:ℚ):
    (sevenWindowRhoHiQ R s0 s1:ℝ)=sevenWindowRhoHi R.real s0 s1:=by
  norm_num [sevenWindowRhoHiQ,sevenWindowRhoHi,sevenWindowFourHiQ,sevenWindowFourHi,
    SevenRectQ.real,sevenCentralRatCast_max,Rat.cast_mul,Rat.cast_div,Rat.cast_neg,Rat.cast_pow]
theorem sevenWindowRaw40LoQ_cast (R:SevenRectQ) (s0 s1:ℚ):
    (sevenWindowRaw40LoQ R s0 s1:ℝ)=sevenWindowRaw40Lo R.real s0 s1:=by
  norm_num [sevenWindowRaw40LoQ,sevenWindowRaw40Lo,sevenWindowFourLoQ,sevenWindowFourLo,
    SevenRectQ.real,sevenCentralRatCast_min,Rat.cast_mul,Rat.cast_div,Rat.cast_pow]
theorem sevenWindowRaw40HiQ_cast (R:SevenRectQ) (s0 s1:ℚ):
    (sevenWindowRaw40HiQ R s0 s1:ℝ)=sevenWindowRaw40Hi R.real s0 s1:=by
  norm_num [sevenWindowRaw40HiQ,sevenWindowRaw40Hi,sevenWindowFourHiQ,sevenWindowFourHi,
    SevenRectQ.real,sevenCentralRatCast_max,Rat.cast_mul,Rat.cast_div,Rat.cast_pow]
theorem sevenWindowHQ_cast (R:SevenRectQ) (s0 s1 r:ℚ):
    (sevenWindowHQ R s0 s1 r:ℝ)=sevenWindowH R.real s0 s1 r:=by
  simp only [sevenWindowHQ,sevenWindowH,sevenCentralRatCast_max,Rat.cast_abs,Rat.cast_sub,
    sevenWindowRhoLoQ_cast,sevenWindowRhoHiQ_cast]
theorem sevenWindowRQ_cast (R:SevenRectQ):
    (sevenWindowRQ R:ℝ)=sevenWindowR R.real:=by
  norm_num [sevenWindowRQ,sevenWindowR,SevenRectQ.real,Rat.cast_div,Rat.cast_add,
    sevenWindowRhoLoQ_cast,sevenWindowRhoHiQ_cast]

def sevenCentralRawBoundQ (D i:ℕ) (b h:ℚ):ℚ:=
  b^(D+2-i)+∑ l∈sevenHigherRows D i,(Nat.choose l i:ℚ)*h^(l-i)*b^(D+2-l)
def sevenCentralRestBoundQ (D i:ℕ) (h r:ℚ):ℚ:=
  (Nat.choose (D+2) i:ℚ)*(((D+1-i:ℕ):ℚ)*h^(D+2-i)+
    ((D+2-i:ℕ):ℚ)*|r| *h^(D+1-i))
def sevenCentralShiftConstQ (D i:ℕ) (r:ℚ):ℚ:=
  -(Nat.choose (D+2) i:ℚ)*(-r)^(D+2-i)

theorem sevenCentralRawBoundQ_cast (D i:ℕ) (b h:ℚ):
    (sevenCentralRawBoundQ D i b h:ℝ)=sevenCentralRawBound D i b h:=by
  simp only [sevenCentralRawBoundQ,sevenCentralRawBound,Rat.cast_add,Rat.cast_pow,
    Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast]
theorem sevenCentralRestBoundQ_cast (D i:ℕ) (h r:ℚ):
    (sevenCentralRestBoundQ D i h r:ℝ)=sevenCentralRestBound D i h r:=by
  simp only [sevenCentralRestBoundQ,sevenCentralRestBound,Rat.cast_mul,Rat.cast_add,
    Rat.cast_pow,Rat.cast_abs,Rat.cast_natCast]
theorem sevenCentralShiftConstQ_cast (D i:ℕ) (r:ℚ):
    (sevenCentralShiftConstQ D i r:ℝ)=sevenCentralShiftConst D i r:=by
  simp only [sevenCentralShiftConstQ,sevenCentralShiftConst,Rat.cast_mul,Rat.cast_neg,
    Rat.cast_pow,Rat.cast_natCast]

def sevenWindowPQ (R:SevenRectQ) (s0 s1 r:ℚ) (j:Fin 38):ℚ:=
  @Fin.addCases 2 36 (fun _=>ℚ)
    (fun i=>if i=0 then (sevenWindowRhoLoQ R s0 s1+sevenWindowRhoHiQ R s0 s1)/2 else 0)
    (fun i=>
      let k:=sevenGraphActiveIndex i
      if k=40 then
        (sevenWindowRaw40LoQ R s0 s1+sevenWindowRaw40HiQ R s0 s1-
          231*(sevenWindowHQ R s0 s1 r)^2)/2+231*r^2
      else if k%2=0 then sevenCentralShiftConstQ 20 (k/2) r
      else sevenCentralShiftConstQ 18 (k/2) r*((s0^3+s1^3)/2)) j

def sevenWindowEQ (R:SevenRectQ) (s0 s1 r:ℚ) (j:Fin 38):ℚ:=
  @Fin.addCases 2 36 (fun _=>ℚ)
    (fun i=>if i=0 then (sevenWindowRhoHiQ R s0 s1-sevenWindowRhoLoQ R s0 s1)/2 else (23/100:ℚ)*s1^5)
    (fun i=>
      let k:=sevenGraphActiveIndex i
      let h:=sevenWindowHQ R s0 s1 r
      let b:ℚ:=(159/100)*s1^2
      if k=40 then
        (sevenWindowRaw40HiQ R s0 s1-sevenWindowRaw40LoQ R s0 s1+231*h^2)/2
      else if k%2=0 then sevenCentralRawBoundQ 20 (k/2) b h+sevenCentralRestBoundQ 20 (k/2) h r
      else 2*s1^3*sevenCentralRawBoundQ 18 (k/2) b h+
        s1^3*sevenCentralRestBoundQ 18 (k/2) h r+
        |sevenCentralShiftConstQ 18 (k/2) r| *(s1^3-s0^3)/2+
        (Nat.choose 19 (k/2):ℚ)*h^(19-k/2)*((23/100:ℚ)*s1^5)) j

theorem sevenWindowPQ_cast (R:SevenRectQ) (s0 s1 r:ℚ) (j:Fin 38):
    (sevenWindowPQ R s0 s1 r j:ℝ)=sevenWindowP R.real s0 s1 r j:=by
  refine @Fin.addCases 2 36 (fun q=>(sevenWindowPQ R s0 s1 r q:ℝ)=sevenWindowP R.real s0 s1 r q) ?_ ?_ j
  · intro i
    simp only [sevenWindowPQ,sevenWindowP,Fin.addCases_left]
    by_cases h:i=0 <;> norm_num [h,Rat.cast_add,Rat.cast_div,
      sevenWindowRhoLoQ_cast,sevenWindowRhoHiQ_cast]
  · intro i
    by_cases h:sevenGraphActiveIndex i=40
    · norm_num [sevenWindowPQ,sevenWindowP,h,Rat.cast_add,Rat.cast_sub,Rat.cast_div,
        Rat.cast_mul,Rat.cast_pow,sevenWindowRaw40LoQ_cast,sevenWindowRaw40HiQ_cast,sevenWindowHQ_cast]
    · by_cases h':sevenGraphActiveIndex i%2=0 <;>
        norm_num [sevenWindowPQ,sevenWindowP,h,h',Rat.cast_add,Rat.cast_div,Rat.cast_mul,
          Rat.cast_pow,sevenCentralShiftConstQ_cast]

theorem sevenWindowEQ_cast (R:SevenRectQ) (s0 s1 r:ℚ) (j:Fin 38):
    (sevenWindowEQ R s0 s1 r j:ℝ)=sevenWindowE R.real s0 s1 r j:=by
  refine @Fin.addCases 2 36 (fun q=>(sevenWindowEQ R s0 s1 r q:ℝ)=sevenWindowE R.real s0 s1 r q) ?_ ?_ j
  · intro i
    simp only [sevenWindowEQ,sevenWindowE,Fin.addCases_left]
    by_cases h:i=0 <;> norm_num [h,Rat.cast_sub,Rat.cast_div,
      Rat.cast_mul,Rat.cast_pow,sevenWindowRhoLoQ_cast,sevenWindowRhoHiQ_cast]
  · intro i
    by_cases h:sevenGraphActiveIndex i=40
    · norm_num [sevenWindowEQ,sevenWindowE,h,Rat.cast_add,Rat.cast_sub,Rat.cast_div,
        Rat.cast_mul,Rat.cast_pow,sevenWindowRaw40LoQ_cast,sevenWindowRaw40HiQ_cast,sevenWindowHQ_cast]
    · by_cases h':sevenGraphActiveIndex i%2=0 <;>
        norm_num [sevenWindowEQ,sevenWindowE,h,h',Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,
          Rat.cast_pow,Rat.cast_abs,Rat.cast_natCast,sevenCentralRawBoundQ_cast,sevenCentralRestBoundQ_cast,
          sevenCentralShiftConstQ_cast,sevenWindowHQ_cast]

#print axioms sevenWindowPQ_cast
#print axioms sevenWindowEQ_cast
end
end ChapterSixVolume
end
