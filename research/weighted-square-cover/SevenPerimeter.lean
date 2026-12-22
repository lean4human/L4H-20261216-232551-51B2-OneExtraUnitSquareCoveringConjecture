import Mathlib

namespace SevenWeights

/-- The weighted perimeter inequality at order seven is inconsistent with
the upper bounds for the boundary and interior tiles. -/
theorem perimeter_contradiction (extra shortfall surplus total : ℝ)
    (extraNonneg : 0 ≤ extra) (shortfallNonneg : 0 ≤ shortfall)
    (surplusNonneg : 0 ≤ surplus)
    (surplusBound : surplus ≤ 2*(Real.sqrt 2-1))
    (deficit : shortfall ≤ extra+surplus)
    (upper : total ≤ 2*(24+extra) + (3*Real.sqrt 2-4+45/100)*shortfall +
      (1-(Real.sqrt 2)⁻¹)*surplus + (336/100)*(26-extra) - 25*(98/100)) :
    total < 112 := by
  let r := Real.sqrt 2
  have rPositive : 0 < r := Real.sqrt_pos.2 (by norm_num)
  have rSquare : r^2 = 2 := Real.sq_sqrt (by norm_num)
  have rUpper : r ≤ 707107/500000 := by
    by_contra! bigger
    have := mul_pos (sub_pos.mpr bigger) (show 0 < r + 707107/500000 by linarith)
    nlinarith
  have invLower : 707/1000 ≤ r⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ rPositive]
    linarith
  have shortCoeff : 3*r-4+45/100 ≤ 693/1000 := by linarith
  have surplusCoeff : 1-r⁻¹ ≤ 293/1000 := by linarith
  change surplus ≤ 2*(r-1) at surplusBound
  change total ≤ 2*(24+extra) + (3*r-4+45/100)*shortfall +
    (1-r⁻¹)*surplus + (336/100)*(26-extra) - 25*(98/100) at upper
  have h1 := mul_le_mul_of_nonneg_right shortCoeff shortfallNonneg
  have h2 := mul_le_mul_of_nonneg_right surplusCoeff surplusNonneg
  have h3 := mul_le_mul_of_nonneg_left deficit (show (0 : ℝ) ≤ 693/1000 by norm_num)
  linarith

theorem large_order_cutoff (n energy : ℝ)
    (fromSections : n < 1 + (71/100)*energy)
    (fromStrips : energy ≤ ((22/10)*1621)^2 + 1) : n < 9100000 := by
  norm_num at fromSections fromStrips ⊢
  linarith

end SevenWeights

#print axioms SevenWeights.perimeter_contradiction
#print axioms SevenWeights.large_order_cutoff
