# Discovery of the three degree-32 A paths

The search below uses floating arithmetic. The [regular exterior
proof](A-ALL-ANGLES.md) starts instead with the printed integer rows,
without any requirement on how the rows were found.

1. Start with the 27 parameters of A from THIRD-DROP-32. The
   coefficient $q$ of $T$ in the half-difference is positive.
   Apply $D_{1/\sqrt q}$ from ANGULAR-DEGREE to set it to one.
   This changes the length of $(U,V)$ and leaves its projective
   direction unchanged. Reduce to the twelve variables in
   A-ALL-ANGLES §3.
2. An initial attempt to continue over the angular variable met
   turning points. Instead retain the third drop $p$ as a free
   variable in the eleven residuals. Replace $b=1/2-f$ by
   $b=p/2-f$, the odd leading coefficient in the high recursion
   by $p/2$ and $V$ by $2(g+af+bd)+pU/2$. The equations are
   homogeneous in the odd inputs. Normalize
   $(B,f,g,y,p)$ to Euclidean norm one. This gives twelve
   equations in thirteen variables.
3. Follow a tangent predictor and perpendicular Newton correction,
   scaling each coordinate by one plus its magnitude. Retain the
   tangent sign by positive pairing with the previous predictor.
   The first direction decreases $U$. Close to large $|h|$ use
   the coordinates $1/h,(\omega_0-j)h,\sigma h$ in place of
   $h,\omega_0,\sigma$. The only occurrences of $\chi$ needed
   there are multiplied by $\omega_0-j$ or $\sigma$. Since
   $\chi/h=(g-dB)/h+2B-f$, the reduced equations extend to these
   coordinates. Passing this pole was useful for discovery, and
   plays no role in the certified connections.
4. For the three chosen portions, $p$ stays away from zero and
   ordinary coordinates suffice. Divide the odd variables by $p$
   to go to $\beta=1$, transferring the tangent by the same
   coordinate change. Normalize the dual normal after weighting
   the tangent entries by $(1+|x_i|)^{-2}$. Choose shorter
   interpolation intervals where the path changes more rapidly.
   The integer table uses units of $10^{-14}$ for both positions
   and normals.

The original numerical search evaluated a compiled scalar differentiation
tape. [The independent floating reconstruction](a_angle_search.py)
requires only NumPy and uses complex-step derivatives on the reduced
equations. Its [replay](a-angle-search-replay.txt) lists the indices
and the differences from the certified table. The two methods can
disagree in their least significant digits. The verification does
not use the reconstruction script or its output.
