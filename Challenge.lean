module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.SpecificLimits.Fibonacci

public section

/- A proof by partial fractions. C. M. Hong, doi:10.5281/zenodo.25645813. -/
namespace Hong250

theorem erdos_250 :
    ∀ x : ℝ, HasSum (fun n : ℕ => ArithmeticFunction.sigma 1 n / (2 : ℝ)^n) x → Irrational x :=
  by sorry

theorem all_bases (b : ℕ) (hb : 2 ≤ b) :
    ∃ x : ℝ, HasSum (fun m : ℕ => ((∑ d ∈ m.divisors, d : ℕ) : ℝ) / (b : ℝ)^m) x ∧
      HasSum (fun k : ℕ => (b : ℝ)^(k+1)/((b : ℝ)^(k+1)-1)^2) x ∧ Irrational x :=
  by sorry

end Hong250
