module

public import Erdos250

public section

/- A proof by partial fractions. C. M. Hong, doi:10.5281/zenodo.25645813. -/
namespace Hong250

theorem erdos_250 :
    ∀ x : ℝ, HasSum (fun n : ℕ => ArithmeticFunction.sigma 1 n / (2 : ℝ)^n) x → Irrational x :=
  E250.formal_250

theorem all_bases (b : ℕ) (hb : 2 ≤ b) :
    ∃ x : ℝ, HasSum (fun m : ℕ => ((∑ d ∈ m.divisors, d : ℕ) : ℝ) / (b : ℝ)^m) x ∧
      HasSum (fun k : ℕ => (b : ℝ)^(k+1)/((b : ℝ)^(k+1)-1)^2) x ∧ Irrational x :=
  E250.paper_theorem b hb

end Hong250
