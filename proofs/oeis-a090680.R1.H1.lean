import OMAReductions.R_oeis_a090680_R1
import Mathlib

/-! Step H1 of reduction oeis-a090680.R1: for 2 <= n <= 100 there is a prime p with n < p < n + A033677 n.
A033677 n is the infimum of a set that contains n, so it belongs to the set: it divides n and its square is at
least n.  A bound p < n + d for every such divisor d therefore bounds p < n + A033677 n; that bound is a finite
check over the divisors of n, done by `decide`.  The witness p is the least prime above n. -/

namespace OMA.A090680H1
open OMA.S_oeis_a090680

theorem lt_of_divisors {n p : ℕ} (hn : 0 < n)
    (h : ∀ d < n + 1, d ∣ n → n ≤ d * d → p < n + d) : p < n + A033677 n := by
  have hne : ({d : ℕ | d ∣ n ∧ n ≤ d * d} : Set ℕ).Nonempty := ⟨n, dvd_refl n, Nat.le_mul_self n⟩
  obtain ⟨hd, hsq⟩ := Nat.sInf_mem hne
  exact h _ (Nat.lt_succ_of_le (Nat.le_of_dvd hn hd)) hd hsq

end OMA.A090680H1

open OMA.A090680H1 in
theorem OMA.solution : OMA.R_oeis_a090680_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨3, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨5, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨5, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨7, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨7, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨11, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨11, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨11, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨11, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨13, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨13, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨17, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨17, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨17, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨17, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨19, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨19, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨23, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨23, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨23, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨23, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨29, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨29, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨29, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨29, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨29, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨29, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨31, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨31, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨37, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨37, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨37, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨37, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨37, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨37, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨41, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨41, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨41, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨41, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨43, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨43, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨47, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨47, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨47, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨47, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨53, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨53, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨53, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨53, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨53, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨53, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨59, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨59, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨59, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨59, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨59, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨59, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨61, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨61, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨67, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨67, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨67, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨67, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨67, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨67, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨71, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨71, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨71, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨71, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨73, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨73, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨79, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨79, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨79, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨79, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨79, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨79, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨83, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨83, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨83, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨83, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨97, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨97, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨97, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨97, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨97, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨97, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨97, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨97, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨101, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨101, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨101, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
  · exact ⟨101, by norm_num, by norm_num, lt_of_divisors (by norm_num) (by decide)⟩
