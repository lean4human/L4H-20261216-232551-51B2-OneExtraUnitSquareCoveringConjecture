import Mathlib.Basic.Real.Basic

def insideUnit37327 (a b c s x y : ℝ) : Prop :=
  |c * (x - a) + s * (y - b)| ≤ 1 / 2 ∧
  |c * (y - b) - s * (x - a)| ≤ 1 / 2

def cover37327 (m : ℕ) (L : ℝ) (a b c s : Fin m → ℝ) : Prop :=
  (∀ i, c i ^ 2 + s i ^ 2 = 1) ∧
  ∀ x y : ℝ, 0 ≤ x → x ≤ L → 0 ≤ y → y ≤ L →
    ∃ i : Fin m, insideUnit37327 (a i) (b i) (c i) (s i) x y

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (L : ℝ), (n : ℝ) < L →
    ∀ a b c s : Fin (n ^ 2 + 1) → ℝ, ¬ cover37327 (n ^ 2 + 1) L a b c s