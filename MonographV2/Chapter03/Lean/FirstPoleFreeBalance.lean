import FirstPoleFreePolynomial

/-! The four unsimplified equations use the original slot combinations.
No division by a possibly vanishing leading coefficient occurs. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail.Quartic.Balanced
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

theorem incompatible {K : Type} [Field K] [CharZero K]
    (d e f D : K) :
    let w := 2*d
    let b := 3*d+2
    let n := -2*f/3+b/4
    let j := e*n
    let p := 2*d^2*f+2*d*n
    let k := b*f+w
    let m := j-p
    e*(D+2*f/3)=e^2+w →
    p+2*j-3*b*(D+2*f/3)/4=0 →
    m-k-b*f+4*d*f-n+2*w/3=0 →
    e*p-4*d^2*f-2*j+p+w*(D-2*f/3-2*d-2/3)=0 →
    2*e^3/3-e^2*(D-2*f/3-b+(k-m+b*f)/2)-
      e*(b*(D-f)-5*k/3+5*m/3)+2*k*b-e*p-b*m=0 → False := by
  intro w b n j p k m hd a y t u
  dsimp only [m,k,p,j,n,b,w] at hd a y t u
  apply no_common_zero d e f
  · linear_combination 12*e*a+9*(3*d+2)*hd
  · linear_combination 12*y
  · linear_combination 6*e*t-12*d*hd
  linear_combination 72*u+72*(e+3*d+2)*hd

#print axioms incompatible
end MultiplicationBudget.BReflection.GeometricMass.Tail.Quartic.Balanced
