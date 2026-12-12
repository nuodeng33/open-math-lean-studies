import Mathlib.Tactic

namespace MF25.ReflectionFifthMatrix

set_option maxHeartbeats 4000000 in
/-- The eight rational rows have trivial kernel. Each linear combination
is one row of the inverse, written with a common denominator. -/
theorem trivial_kernel {F : Type*} [Field F] [CharZero F] (T W Y f U L K e : F)
    (h1 : 2*T - 3*W + Y - 2*f - 5*e/4 = 0)
    (h2 : -T + U - 2*f/3 + 3*e/2 = 0)
    (h3 : L - 2*U/3 - e/2 = 0)
    (h4 : 3*T/4 - 9*Y/16 + f/2 - e/27 = 0)
    (h5 : 9*K/16 - 3*L/4 + 9*Y/16 + 3*f/4 + 11*e/24 = 0)
    (h6 : -9*L/16 - 27*T/32 - 3*U/4 + 9*W/16 + 27*Y/32 - 9*f/8 + 103*e/192 = 0)
    (h7 : 27*K/64 - 9*U/16 - 27*f/16 + 15*e/32 = 0)
    (h8 : K + U - W - 14*f/3 - 23*e/12 = 0) :
    T = 0 ∧ W = 0 ∧ Y = 0 ∧ f = 0 ∧ U = 0 ∧ L = 0 ∧ K = 0 ∧ e = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination
      (999378 * h1 + 4696920 * h2 + 6896178 * h3 + 17624736 * h4
        + 2541744 * h5 + 8870880 * h6 - 8110144 * h7 + 1991736 * h8) / 3035583
  · linear_combination
      (32022 * h1 + 6337629 * h2 + 9991683 * h3 + 23407956 * h4
        + 3293460 * h5 + 13371712 * h6 - 12398576 * h7 + 3378078 * h8) / 4047444
  · linear_combination
      (1144476 * h1 + 5254200 * h2 + 8271396 * h3 + 15092352 * h4
        + 3602736 * h5 + 9901056 * h6 - 9866560 * h7 + 2135916 * h8) / 3035583
  · linear_combination
      (-124821 * h1 - 662418 * h2 - 633987 * h3 - 2100924 * h4
        + 188388 * h5 - 1378272 * h6 + 698896 * h7 - 400815 * h8) / 2023722
  · linear_combination
      (84996 * h1 + 937629 * h2 + 995751 * h3 + 2389284 * h4
        + 417156 * h5 + 1214016 * h6 - 1570480 * h7 + 427896 * h8) / 674574
  · linear_combination
      (279342 * h1 + 2508759 * h2 + 4411071 * h3 + 5839020 * h4
        + 1023852 * h5 + 2879040 * h6 - 3217424 * h7 + 781434 * h8) / 2023722
  · linear_combination
      (-603450 * h1 - 460404 * h2 + 851094 * h3 - 1804680 * h4
        + 3001464 * h5 - 2488896 * h6 + 2220832 * h7 + 410346 * h8) / 3035583
  · linear_combination
      (12150 * h1 + 70389 * h2 + 43983 * h3 + 117828 * h4
        + 21060 * h5 + 50112 * h6 - 8496 * h7 - 8262 * h8) / 112429

#print axioms trivial_kernel

end MF25.ReflectionFifthMatrix
