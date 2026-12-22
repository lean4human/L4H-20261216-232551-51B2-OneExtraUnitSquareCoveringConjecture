-- The inward corner-square argument and constants are from AlyciaBHZ,
-- issue 2, comment 7934993761, with the earlier strip argument in comment 7897413984.
import Target
import Mathlib

namespace CornerProjection

private noncomputable def inwardSign (x : ℝ) : ℝ :=
  if 0 ≤ x then -1 else 1

private theorem inwardSign_cases (x : ℝ) : inwardSign x = -1 ∨ inwardSign x = 1 := by
  unfold inwardSign
  split <;> simp

private theorem inward_abs_bound {x u d : ℝ} (inside : |x| ≤ 1/2) (size : |u| ≤ d)
    (small : d ≤ 1/2) (inward : 0 ≤ inwardSign x * u) : |x+u| ≤ 1/2 := by
  rw [abs_le] at inside size ⊢
  by_cases sign : 0 ≤ x
  · simp [inwardSign, sign] at inward
    constructor <;> linarith
  · simp [inwardSign, sign] at inward
    constructor <;> linarith

/-- Outside the four inward corner squares of side d, an occupied tile
contains a radius-d half-disk centered at the specified point. The normal
is one of the four oriented tile coordinate directions. -/
theorem tile_contains_inward_half_disk {a b c s x y d : ℝ}
    (unit : c^2+s^2 = 1) (nonnegative : 0 ≤ d) (small : d ≤ 1/2)
    (inside : insideUnit37327 a b c s x y)
    (outside : ¬ (1/2-d ≤ |c*(x-a)+s*(y-b)| ∧ 1/2-d ≤ |c*(y-b)-s*(x-a)|)) :
    ∃ normalX normalY : ℝ, normalX^2+normalY^2 = 1 ∧
      ((normalX = c ∧ normalY = s) ∨ (normalX = -c ∧ normalY = -s) ∨
        (normalX = -s ∧ normalY = c) ∨ (normalX = s ∧ normalY = -c)) ∧
        ∀ dx dy : ℝ, dx^2+dy^2 ≤ d^2 → 0 ≤ normalX*dx+normalY*dy →
          insideUnit37327 a b c s (x+dx) (y+dy) := by
  let u := c*(x-a)+s*(y-b)
  let v := c*(y-b)-s*(x-a)
  change |u| ≤ 1/2 ∧ |v| ≤ 1/2 at inside
  change ¬ (1/2-d ≤ |u| ∧ 1/2-d ≤ |v|) at outside
  have shiftBounds (dx dy : ℝ) (radius : dx^2+dy^2 ≤ d^2) :
      |c*dx+s*dy| ≤ d ∧ |c*dy-s*dx| ≤ d := by
    have eq : (c*dx+s*dy)^2+(c*dy-s*dx)^2 = dx^2+dy^2 := by
      calc
        _ = (c^2+s^2)*(dx^2+dy^2) := by ring
        _ = _ := by rw [unit, one_mul]
    constructor
    · apply (sq_le_sq₀ (abs_nonneg _) nonnegative).mp
      rw [sq_abs]
      nlinarith [sq_nonneg (c*dy-s*dx)]
    · apply (sq_le_sq₀ (abs_nonneg _) nonnegative).mp
      rw [sq_abs]
      nlinarith [sq_nonneg (c*dx+s*dy)]
  have extend (dx dy : ℝ) (hu : |u+(c*dx+s*dy)| ≤ 1/2)
      (hv : |v+(c*dy-s*dx)| ≤ 1/2) : insideUnit37327 a b c s (x+dx) (y+dy) := by
    have first : c*(x+dx-a)+s*(y+dy-b) = u+(c*dx+s*dy) := by dsimp [u]; ring
    have second : c*(y+dy-b)-s*(x+dx-a) = v+(c*dy-s*dx) := by dsimp [v]; ring
    unfold insideUnit37327
    rw [first,second]
    exact ⟨hu,hv⟩
  by_cases clearU : |u| ≤ 1/2-d
  · have signs := inwardSign_cases v
    refine ⟨-inwardSign v*s, inwardSign v*c, ?_, ?_, ?_⟩
    · rcases signs with sign | sign <;> rw [sign] <;> nlinarith only [unit]
    · rcases signs with sign | sign
      · exact Or.inr (Or.inr (Or.inr ⟨by rw [sign]; ring, by rw [sign]; ring⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨by rw [sign]; ring, by rw [sign]; ring⟩))
    · intro dx dy radius half
      obtain ⟨du,dv⟩ := shiftBounds dx dy radius
      have equality : inwardSign v*(c*dy-s*dx) = (-inwardSign v*s)*dx+(inwardSign v*c)*dy := by
        ring
      have direction : 0 ≤ inwardSign v*(c*dy-s*dx) := by rwa [equality]
      exact extend dx dy ((abs_add_le _ _).trans (by linarith))
        (inward_abs_bound inside.2 dv small direction)
  · have clearV : |v| ≤ 1/2-d := by
      by_contra! blocked
      exact outside ⟨by linarith, by linarith⟩
    have signs := inwardSign_cases u
    refine ⟨inwardSign u*c, inwardSign u*s, ?_, ?_, ?_⟩
    · rcases signs with sign | sign <;> rw [sign] <;> nlinarith only [unit]
    · rcases signs with sign | sign
      · exact Or.inr (Or.inl ⟨by rw [sign]; ring, by rw [sign]; ring⟩)
      · exact Or.inl ⟨by rw [sign]; ring, by rw [sign]; ring⟩
    · intro dx dy radius half
      obtain ⟨du,dv⟩ := shiftBounds dx dy radius
      have equality : inwardSign u*(c*dx+s*dy) = (inwardSign u*c)*dx+(inwardSign u*s)*dy := by
        ring
      have direction : 0 ≤ inwardSign u*(c*dx+s*dy) := by rwa [equality]
      exact extend dx dy (inward_abs_bound inside.1 du small direction)
        ((abs_add_le _ _).trans (by linarith))

/-- The projection diameter of an inward corner square is at most its
diagonal length. Here dx and dy are differences in the tile frame. -/
theorem corner_projection_bound {a b dx dy d : ℝ}
    (direction : a^2+b^2 = 1) (nonnegative : 0 ≤ d) (xSize : |dx| ≤ d)
    (ySize : |dy| ≤ d) : |a*dx+b*dy| ≤ Real.sqrt 2*d := by
  have coordSquare {u : ℝ} (bound : |u| ≤ d) : u^2 ≤ d^2 := by
    have sq := (sq_le_sq₀ (abs_nonneg u) nonnegative).mpr bound
    rwa [sq_abs] at sq
  have cs : (a*dx+b*dy)^2 ≤ (a^2+b^2)*(dx^2+dy^2) := by
    nlinarith only [sq_nonneg (a*dy-b*dx)]
  rw [direction, one_mul] at cs
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  linarith [coordSquare xSize, coordSquare ySize]

theorem projected_corner_clearance : Real.sqrt 2*(68/10000:ℝ) < 9622/1000000 := by
  have square : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  apply (sq_lt_sq₀ (by positivity) (by norm_num)).mp
  rw [mul_pow, square]
  norm_num

/-- The rounded-neighborhood estimate from the strip argument allows at most
39 labeled vertices. The excess area is bounded above by one. -/
theorem corner_label_count {pi excess : ℝ} {count : ℕ} (piLower : 31415/10000 < pi)
    (piUpper : pi < 22/7) (excessBound : excess ≤ 1)
    (area : (count : ℝ)*pi/16 ≤
      (2975/1000)*(75/100) + 2*(3725/1000)*(509622/1000000) +
      pi*(509622/1000000)^2 + excess) : count ≤ 39 := by
  by_contra! more
  have forty : (40 : ℝ) ≤ (count : ℝ) := by exact_mod_cast (show 40 ≤ count by omega)
  have lower := mul_le_mul_of_nonneg_right forty (show 0 ≤ pi by linarith)
  norm_num at area
  linarith

/-- At most 39 excluded projection intervals leave a positive measure of
good offsets. The last inequality gives the coefficient in the strip estimate. -/
theorem good_offset_arithmetic {count : ℕ} (bounded : count ≤ 39) :
    (3747/10000 : ℝ) < 75/100 - (count : ℝ)*(9622/1000000) ∧
      (2 : ℝ) < 785*(3747/10000)*(68/10000) := by
  have countReal : (count : ℝ) ≤ 39 := by exact_mod_cast bounded
  constructor
  · norm_num
    linarith
  · norm_num

/-- Arithmetic conclusion given the geometric strip and grid estimates. -/
theorem improved_order_cutoff {n energy excess : ℝ}
    (nonnegative : 0 ≤ excess) (excessBound : excess < 1)
    (sections : n < 1 + (71/100)*energy)
    (strips : energy ≤ ((22/10)*785*excess)^2+excess) : n < 2117598 := by
  have square : ((22/10:ℝ)*785*excess)^2 ≤ ((22/10:ℝ)*785)^2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mpr
    linarith
  norm_num at sections strips square ⊢
  linarith

end CornerProjection

#print axioms CornerProjection.tile_contains_inward_half_disk
#print axioms CornerProjection.corner_projection_bound
#print axioms CornerProjection.projected_corner_clearance
#print axioms CornerProjection.corner_label_count
#print axioms CornerProjection.improved_order_cutoff
#print axioms CornerProjection.good_offset_arithmetic
