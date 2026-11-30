import Mathlib

/-!
# A349827: Iterate x -> A349824(x) starting at n; a(n) is the greatest term in the trajectory, or -1 if the trajectory increases for ever.

Source: https://oeis.org/A349827
Credit: @CrimsonSithria

The open content of the entry is the conjecture stated in its comment:

"It is conjectured that every trajectory eventually reaches one of the fixed points
{primes union 0, 27, 30} or the loop (28, 33)."

The iteration map is A349824: `a(n)` is the number of prime factors of `n` counted with
repetition (A001222) times the sum of the prime factors of `n` counted with repetition
(A001414), with `a(0) = 0`. The fixed points are exactly the primes (since a prime `p`
maps to `1 * p = p`), `0`, `27` and `30`; the loop is `28 ↦ 33 ↦ 28`.
-/

namespace OMA.S_oeis_a349827

/-- The iteration map of OEIS A349824: the number of prime factors of `n` counted with
repetition times their sum counted with repetition. `Nat.primeFactorsList` is the list of
prime factors of `n` in increasing order, with repetition; it is empty for `n ≤ 1`, so
`step 0 = step 1 = 0`, matching A349824. -/
def step (n : ℕ) : ℕ := n.primeFactorsList.length * n.primeFactorsList.sum

/-- The conjecture of A349827: iterating `step` from any starting value eventually reaches
one of the fixed points — the primes, `0`, `27`, `30` — or the loop `(28, 33)`. Reaching
`28` or `33` at some iterate means the trajectory enters the loop, since `step 28 = 33`
and `step 33 = 28`; reaching a prime, `0`, `27` or `30` means the trajectory is fixed there. -/
theorem main : ∀ n : ℕ, ∃ k : ℕ,
    (step^[k] n).Prime ∨ step^[k] n = 0 ∨ step^[k] n = 27 ∨ step^[k] n = 30 ∨
      step^[k] n = 28 ∨ step^[k] n = 33 := by
  sorry

end OMA.S_oeis_a349827
