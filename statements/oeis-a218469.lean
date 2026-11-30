import Mathlib

/-!
# A218469: Number of partitions of n into at most three distinct primes (including 1).

Source: https://oeis.org/A218469
Credit: @CrimsonSithria

The open content of the entry is the conjecture stated in its comment, a form of the
strong Goldbach conjecture with the base `{1} ∪ primes`:

"any positive integer is the sum of at most three distinct terms",

where a "term" is a noncomposite positive integer, that is, `1` or a prime. The
summands must be distinct. The statement is stated here for every `n`: the case
`n = 0` is vacuously witnessed by the empty set of summands, and `1` is witnessed
by `{1}`.
-/

namespace OMA.S_oeis_a218469

/-- The strong Goldbach conjecture over the noncomposites `{1} ∪ primes`, as stated in
the comment of A218469: every positive integer is a sum of at most three distinct terms,
each of which is `1` or a prime. -/
theorem main : ∀ n : ℕ, ∃ s : Finset ℕ,
    s.card ≤ 3 ∧ (∀ m ∈ s, m = 1 ∨ m.Prime) ∧ ∑ m ∈ s, m = n := by
  sorry

end OMA.S_oeis_a218469
