import Mathlib

namespace SevenWeights

noncomputable def halfAngleCos (u : ℝ) : ℝ := (1-u^2)/(1+u^2)
noncomputable def halfAngleSin (u : ℝ) : ℝ := 2*u/(1+u^2)

theorem halfAngle_unit (u : ℝ) : halfAngleCos u^2 + halfAngleSin u^2 = 1 := by
  have nonzero : 1+u^2 ≠ 0 := by positivity
  unfold halfAngleCos halfAngleSin
  field_simp
  ring

theorem halfAngle_difference (u v : ℝ) :
    (halfAngleCos u - halfAngleCos v)^2 + (halfAngleSin u - halfAngleSin v)^2 ≤
      4*(u-v)^2 := by
  have positiveU : 0 < 1+u^2 := by positivity
  have positiveV : 0 < 1+v^2 := by positivity
  have exactDistance :
      (halfAngleCos u - halfAngleCos v)^2 + (halfAngleSin u - halfAngleSin v)^2 =
        4*(u-v)^2/((1+u^2)*(1+v^2)) := by
    unfold halfAngleCos halfAngleSin
    field_simp
    ring
  rw [exactDistance, div_le_iff₀ (mul_pos positiveU positiveV)]
  have product : 1 ≤ (1+u^2)*(1+v^2) := by
    nlinarith [mul_nonneg (sq_nonneg u) (sq_nonneg v)]
  nlinarith only [mul_le_mul_of_nonneg_left product (show 0 ≤ 4*(u-v)^2 by positivity)]

private theorem abs_dot_le {a b x y R S : ℝ} (radius : 0 ≤ R) (size : 0 ≤ S)
    (ab : a^2+b^2 ≤ R^2) (xy : x^2+y^2 ≤ S^2) :
    |a*x+b*y| ≤ R*S := by
  have rearrange :
      (a*x+b*y)^2 ≤ (a^2+b^2)*(x^2+y^2) := by
    nlinarith only [sq_nonneg (a*y-b*x)]
  have gain : (a^2+b^2)*(x^2+y^2) ≤ R^2*S^2 :=
    mul_le_mul ab xy (by positivity) (by positivity)
  by_contra! impossible
  have product := mul_pos (sub_pos.mpr impossible)
    (show 0 < |a*x+b*y| + R*S by
      have := mul_nonneg radius size
      linarith)
  nlinarith only [product, sq_abs (a*x+b*y), rearrange.trans gain]

theorem midpoint_projection {u v x y dx dy a b : ℝ}
    (aNonneg : 0 ≤ a) (bNonneg : 0 ≤ b)
    (angle : |u-v| ≤ b) (point : x^2+y^2 ≤ 1)
    (dxBound : |dx| ≤ a) (dyBound : |dy| ≤ a)
    (inside : |halfAngleCos u*x+halfAngleSin u*y| ≤ 1/2) :
    |halfAngleCos v*(x+dx)+halfAngleSin v*(y+dy)| ≤ 1/2+2*b+3*a/2 := by
  have square_le {t k : ℝ} (nonneg : 0 ≤ k) (bound : |t| ≤ k) : t^2 ≤ k^2 := by
    nlinarith only [sq_abs t, mul_nonneg (sub_nonneg.mpr bound)
      (add_nonneg nonneg (abs_nonneg t))]
  have angleSq : (u-v)^2 ≤ b^2 := square_le bNonneg angle
  have delta : (halfAngleCos v-halfAngleCos u)^2 +
      (halfAngleSin v-halfAngleSin u)^2 ≤ (2*b)^2 := by
    have := halfAngle_difference u v
    nlinarith only [this, angleSq]
  have moved : dx^2+dy^2 ≤ (3*a/2)^2 := by
    nlinarith only [square_le aNonneg dxBound, square_le aNonneg dyBound, sq_nonneg a]
  have pointUnit : x^2+y^2 ≤ (1:ℝ)^2 := by simpa only [one_pow] using point
  have orientationUnit : halfAngleCos v^2+halfAngleSin v^2 ≤ (1:ℝ)^2 := by
    simpa only [one_pow] using (halfAngle_unit v).le
  have rotated := abs_dot_le (show 0 ≤ 2*b by positivity) zero_le_one delta pointUnit
  have shifted := abs_dot_le zero_le_one (show 0 ≤ 3*a/2 by positivity) orientationUnit moved
  have split : halfAngleCos v*(x+dx)+halfAngleSin v*(y+dy) =
      (halfAngleCos u*x+halfAngleSin u*y) +
      ((halfAngleCos v-halfAngleCos u)*x+(halfAngleSin v-halfAngleSin u)*y) +
      (halfAngleCos v*dx+halfAngleSin v*dy) := by ring
  rw [split]
  calc
    _ ≤ |(halfAngleCos u*x+halfAngleSin u*y) +
        ((halfAngleCos v-halfAngleCos u)*x+(halfAngleSin v-halfAngleSin u)*y)| +
        |halfAngleCos v*dx+halfAngleSin v*dy| := abs_add_le _ _
    _ ≤ 1/2+2*b+3*a/2 := by
      have combining := abs_add_le
        (halfAngleCos u*x+halfAngleSin u*y)
        ((halfAngleCos v-halfAngleCos u)*x+(halfAngleSin v-halfAngleSin u)*y)
      linarith

end SevenWeights

#print axioms SevenWeights.midpoint_projection
