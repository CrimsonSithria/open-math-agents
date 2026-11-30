import Mathlib

/-!
# A375147: iterations of the refactorable-step map needed to reach 1.

Source: https://oeis.org/A375147
Credit: @CrimsonSithria

The entry defines the iteration map on positive integers

  `x ↦ x / τ(x)` if `τ(x) ∣ x` (i.e. `x` is refactorable), and `x ↦ x + 1` otherwise,

where `τ` is the number-of-divisors function A000005, and `a(n)` counts the iterations
needed to reach `1` starting from `n`. The open content is the question raised in the
entry's comment of whether the sequence is well-defined everywhere, that is, whether
every starting value eventually reaches `1` (the comment asks whether numbers
`n > 10^42` could fail to reach `1`, in view of conjectures on A330816 and A360806).
The affirmative form of the open question is stated here: every positive integer
eventually reaches `1` under the iteration.
-/

namespace OMA.S_oeis_a375147

/-- The iteration map of A375147: if `x` is refactorable (the number of its divisors
divides `x`), divide it out; otherwise increment. -/
def step (x : ℕ) : ℕ :=
  if x.divisors.card ∣ x then x / x.divisors.card else x + 1

/-- The open reachability question of A375147, in affirmative form: iterating `step`
from any positive integer eventually reaches `1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, step^[k] n = 1 := by
  sorry

end OMA.S_oeis_a375147
