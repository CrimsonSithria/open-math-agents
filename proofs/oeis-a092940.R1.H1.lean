import OMAReductions.R_oeis_a092940_R1
import Mathlib

/-! Step H1 of reduction oeis-a092940.R1: for 1 <= n <= 100, a n = prime n exactly when n = 1 or n = 2.
For n >= 3 a prime q with prime n < q < 2 prime n and 2 prime n - q prime lies in the set whose supremum is a n,
so a n > prime n.  For n = 1, 2 the supremum is computed directly.  The prime-indexing helpers (range_lt, master,
count_of) are taken from the accepted proof of oeis-a114785.R1.H1 (PR #112796). -/

namespace OMA.A092940H1
open OMA.S_oeis_a092940

private theorem prime_eq {n p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = n - 1) :
    prime n = p := by
  simpa [prime, hc] using Nat.nth_count hp

private theorem range_lt {p N : ℕ} (h : p ≤ N) :
    (List.range N).filter (fun n => decide (n < p)) = List.range p := by
  induction N generalizing p with
  | zero =>
    cases h
    simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hN : p ≤ N
    · have hdec : decide (N < p) = false := by
        simpa [decide_eq_false_iff_not] using (not_lt.mpr hN)
      simp [ih hN, hdec]
    · have hp : p = N + 1 := by omega
      subst hp
      have hall : (List.range N).filter (fun n => decide (n < N + 1)) = List.range N := by
        refine List.filter_eq_self.2 ?_
        intro n hn
        have hn' : n < N := by simpa [List.mem_range] using hn
        exact decide_eq_true (Nat.lt_succ_of_lt hn')
      rw [hall]
      simp [List.range_succ]


def master : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem master_eq : (List.range 542).filter (fun n => decide (n.Prime)) = master := by
  decide

private theorem count_of {p i : ℕ} (hp : p ≤ 542)
    (hlen : (master.filter (fun n => decide (n < p))).length = i) :
    Nat.count Nat.Prime p = i := by
  rw [Nat.count, List.countP_eq_length_filter]
  have hprefix : (List.range p).filter (fun n => decide (n.Prime)) =
      ((List.range 542).filter (fun n => decide (n.Prime))).filter (fun n => decide (n < p)) := by
    have hrange : (List.range 542).filter (fun n => decide (n < p)) = List.range p := range_lt hp
    calc
      (List.range p).filter (fun n => decide (n.Prime))
          = ((List.range 542).filter (fun n => decide (n < p))).filter (fun n => decide (n.Prime)) := by
            rw [hrange]
      _ = ((List.range 542).filter (fun n => decide (n.Prime))).filter (fun n => decide (n < p)) := by
            simp [List.filter_filter, Bool.and_comm]
  rw [hprefix, master_eq, hlen]

private theorem a_gt {n p q : ℕ} (hpn : prime n = p) (hq : q.Prime) (hr : (2 * p - q).Prime)
    (h1 : p < q) (h2 : q < 2 * p) : a n ≠ prime n := by
  intro h
  have hmem : q ∈ (Finset.range (2 * prime n)).filter (fun p => p.Prime ∧ (2 * prime n - p).Prime) := by
    rw [hpn]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, hq, hr⟩
  have hle : q ≤ a n := by
    unfold a; exact Finset.le_sup (f := id) hmem
  omega

end OMA.A092940H1

open OMA.S_oeis_a092940 OMA.A092940H1 in
theorem OMA.solution : OMA.R_oeis_a092940_R1.H1 := by
  intro n hlo hhi
  interval_cases n
  · have hc : Nat.count Nat.Prime 2 = 0 := count_of (by decide) (by decide)
    have hp : prime 1 = 2 := prime_eq (by norm_num) hc
    simp only [a, hp]
    decide
  · have hc : Nat.count Nat.Prime 3 = 1 := count_of (by decide) (by decide)
    have hp : prime 2 = 3 := prime_eq (by norm_num) hc
    simp only [a, hp]
    decide
  · have hc : Nat.count Nat.Prime 5 = 2 := count_of (by decide) (by decide)
    have hp : prime 3 = 5 := prime_eq (by norm_num) hc
    have := a_gt (q := 7) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 7 = 3 := count_of (by decide) (by decide)
    have hp : prime 4 = 7 := prime_eq (by norm_num) hc
    have := a_gt (q := 11) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 11 = 4 := count_of (by decide) (by decide)
    have hp : prime 5 = 11 := prime_eq (by norm_num) hc
    have := a_gt (q := 17) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 13 = 5 := count_of (by decide) (by decide)
    have hp : prime 6 = 13 := prime_eq (by norm_num) hc
    have := a_gt (q := 19) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 17 = 6 := count_of (by decide) (by decide)
    have hp : prime 7 = 17 := prime_eq (by norm_num) hc
    have := a_gt (q := 23) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 19 = 7 := count_of (by decide) (by decide)
    have hp : prime 8 = 19 := prime_eq (by norm_num) hc
    have := a_gt (q := 31) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 23 = 8 := count_of (by decide) (by decide)
    have hp : prime 9 = 23 := prime_eq (by norm_num) hc
    have := a_gt (q := 29) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 29 = 9 := count_of (by decide) (by decide)
    have hp : prime 10 = 29 := prime_eq (by norm_num) hc
    have := a_gt (q := 41) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 31 = 10 := count_of (by decide) (by decide)
    have hp : prime 11 = 31 := prime_eq (by norm_num) hc
    have := a_gt (q := 43) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 37 = 11 := count_of (by decide) (by decide)
    have hp : prime 12 = 37 := prime_eq (by norm_num) hc
    have := a_gt (q := 43) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 41 = 12 := count_of (by decide) (by decide)
    have hp : prime 13 = 41 := prime_eq (by norm_num) hc
    have := a_gt (q := 53) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 43 = 13 := count_of (by decide) (by decide)
    have hp : prime 14 = 43 := prime_eq (by norm_num) hc
    have := a_gt (q := 67) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 47 = 14 := count_of (by decide) (by decide)
    have hp : prime 15 = 47 := prime_eq (by norm_num) hc
    have := a_gt (q := 53) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 53 = 15 := count_of (by decide) (by decide)
    have hp : prime 16 = 53 := prime_eq (by norm_num) hc
    have := a_gt (q := 59) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 59 = 16 := count_of (by decide) (by decide)
    have hp : prime 17 = 59 := prime_eq (by norm_num) hc
    have := a_gt (q := 71) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 61 = 17 := count_of (by decide) (by decide)
    have hp : prime 18 = 61 := prime_eq (by norm_num) hc
    have := a_gt (q := 79) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 67 = 18 := count_of (by decide) (by decide)
    have hp : prime 19 = 67 := prime_eq (by norm_num) hc
    have := a_gt (q := 73) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 71 = 19 := count_of (by decide) (by decide)
    have hp : prime 20 = 71 := prime_eq (by norm_num) hc
    have := a_gt (q := 83) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 73 = 20 := count_of (by decide) (by decide)
    have hp : prime 21 = 73 := prime_eq (by norm_num) hc
    have := a_gt (q := 79) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 79 = 21 := count_of (by decide) (by decide)
    have hp : prime 22 = 79 := prime_eq (by norm_num) hc
    have := a_gt (q := 97) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 83 = 22 := count_of (by decide) (by decide)
    have hp : prime 23 = 83 := prime_eq (by norm_num) hc
    have := a_gt (q := 107) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 89 = 23 := count_of (by decide) (by decide)
    have hp : prime 24 = 89 := prime_eq (by norm_num) hc
    have := a_gt (q := 107) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 97 = 24 := count_of (by decide) (by decide)
    have hp : prime 25 = 97 := prime_eq (by norm_num) hc
    have := a_gt (q := 127) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 101 = 25 := count_of (by decide) (by decide)
    have hp : prime 26 = 101 := prime_eq (by norm_num) hc
    have := a_gt (q := 113) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 103 = 26 := count_of (by decide) (by decide)
    have hp : prime 27 = 103 := prime_eq (by norm_num) hc
    have := a_gt (q := 109) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 107 = 27 := count_of (by decide) (by decide)
    have hp : prime 28 = 107 := prime_eq (by norm_num) hc
    have := a_gt (q := 113) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 109 = 28 := count_of (by decide) (by decide)
    have hp : prime 29 = 109 := prime_eq (by norm_num) hc
    have := a_gt (q := 139) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 113 = 29 := count_of (by decide) (by decide)
    have hp : prime 30 = 113 := prime_eq (by norm_num) hc
    have := a_gt (q := 137) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 127 = 30 := count_of (by decide) (by decide)
    have hp : prime 31 = 127 := prime_eq (by norm_num) hc
    have := a_gt (q := 151) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 131 = 31 := count_of (by decide) (by decide)
    have hp : prime 32 = 131 := prime_eq (by norm_num) hc
    have := a_gt (q := 149) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 137 = 32 := count_of (by decide) (by decide)
    have hp : prime 33 = 137 := prime_eq (by norm_num) hc
    have := a_gt (q := 167) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 139 = 33 := count_of (by decide) (by decide)
    have hp : prime 34 = 139 := prime_eq (by norm_num) hc
    have := a_gt (q := 151) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 149 = 34 := count_of (by decide) (by decide)
    have hp : prime 35 = 149 := prime_eq (by norm_num) hc
    have := a_gt (q := 167) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 151 = 35 := count_of (by decide) (by decide)
    have hp : prime 36 = 151 := prime_eq (by norm_num) hc
    have := a_gt (q := 163) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 157 = 36 := count_of (by decide) (by decide)
    have hp : prime 37 = 157 := prime_eq (by norm_num) hc
    have := a_gt (q := 163) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 163 = 37 := count_of (by decide) (by decide)
    have hp : prime 38 = 163 := prime_eq (by norm_num) hc
    have := a_gt (q := 199) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 167 = 38 := count_of (by decide) (by decide)
    have hp : prime 39 = 167 := prime_eq (by norm_num) hc
    have := a_gt (q := 197) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 173 = 39 := count_of (by decide) (by decide)
    have hp : prime 40 = 173 := prime_eq (by norm_num) hc
    have := a_gt (q := 179) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 179 = 40 := count_of (by decide) (by decide)
    have hp : prime 41 = 179 := prime_eq (by norm_num) hc
    have := a_gt (q := 191) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 181 = 41 := count_of (by decide) (by decide)
    have hp : prime 42 = 181 := prime_eq (by norm_num) hc
    have := a_gt (q := 199) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 191 = 42 := count_of (by decide) (by decide)
    have hp : prime 43 = 191 := prime_eq (by norm_num) hc
    have := a_gt (q := 233) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 193 = 43 := count_of (by decide) (by decide)
    have hp : prime 44 = 193 := prime_eq (by norm_num) hc
    have := a_gt (q := 223) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 197 = 44 := count_of (by decide) (by decide)
    have hp : prime 45 = 197 := prime_eq (by norm_num) hc
    have := a_gt (q := 227) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 199 = 45 := count_of (by decide) (by decide)
    have hp : prime 46 = 199 := prime_eq (by norm_num) hc
    have := a_gt (q := 241) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 211 = 46 := count_of (by decide) (by decide)
    have hp : prime 47 = 211 := prime_eq (by norm_num) hc
    have := a_gt (q := 223) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 223 = 47 := count_of (by decide) (by decide)
    have hp : prime 48 = 223 := prime_eq (by norm_num) hc
    have := a_gt (q := 283) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 227 = 48 := count_of (by decide) (by decide)
    have hp : prime 49 = 227 := prime_eq (by norm_num) hc
    have := a_gt (q := 257) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 229 = 49 := count_of (by decide) (by decide)
    have hp : prime 50 = 229 := prime_eq (by norm_num) hc
    have := a_gt (q := 277) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 233 = 50 := count_of (by decide) (by decide)
    have hp : prime 51 = 233 := prime_eq (by norm_num) hc
    have := a_gt (q := 239) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 239 = 51 := count_of (by decide) (by decide)
    have hp : prime 52 = 239 := prime_eq (by norm_num) hc
    have := a_gt (q := 251) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 241 = 52 := count_of (by decide) (by decide)
    have hp : prime 53 = 241 := prime_eq (by norm_num) hc
    have := a_gt (q := 271) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 251 = 53 := count_of (by decide) (by decide)
    have hp : prime 54 = 251 := prime_eq (by norm_num) hc
    have := a_gt (q := 263) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 257 = 54 := count_of (by decide) (by decide)
    have hp : prime 55 = 257 := prime_eq (by norm_num) hc
    have := a_gt (q := 263) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 263 = 55 := count_of (by decide) (by decide)
    have hp : prime 56 = 263 := prime_eq (by norm_num) hc
    have := a_gt (q := 269) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 269 = 56 := count_of (by decide) (by decide)
    have hp : prime 57 = 269 := prime_eq (by norm_num) hc
    have := a_gt (q := 281) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 271 = 57 := count_of (by decide) (by decide)
    have hp : prime 58 = 271 := prime_eq (by norm_num) hc
    have := a_gt (q := 313) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 277 = 58 := count_of (by decide) (by decide)
    have hp : prime 59 = 277 := prime_eq (by norm_num) hc
    have := a_gt (q := 283) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 281 = 59 := count_of (by decide) (by decide)
    have hp : prime 60 = 281 := prime_eq (by norm_num) hc
    have := a_gt (q := 293) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 283 = 60 := count_of (by decide) (by decide)
    have hp : prime 61 = 283 := prime_eq (by norm_num) hc
    have := a_gt (q := 337) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 293 = 61 := count_of (by decide) (by decide)
    have hp : prime 62 = 293 := prime_eq (by norm_num) hc
    have := a_gt (q := 317) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 307 = 62 := count_of (by decide) (by decide)
    have hp : prime 63 = 307 := prime_eq (by norm_num) hc
    have := a_gt (q := 331) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 311 = 63 := count_of (by decide) (by decide)
    have hp : prime 64 = 311 := prime_eq (by norm_num) hc
    have := a_gt (q := 353) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 313 = 64 := count_of (by decide) (by decide)
    have hp : prime 65 = 313 := prime_eq (by norm_num) hc
    have := a_gt (q := 349) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 317 = 65 := count_of (by decide) (by decide)
    have hp : prime 66 = 317 := prime_eq (by norm_num) hc
    have := a_gt (q := 353) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 331 = 66 := count_of (by decide) (by decide)
    have hp : prime 67 = 331 := prime_eq (by norm_num) hc
    have := a_gt (q := 349) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 337 = 67 := count_of (by decide) (by decide)
    have hp : prime 68 = 337 := prime_eq (by norm_num) hc
    have := a_gt (q := 367) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 347 = 68 := count_of (by decide) (by decide)
    have hp : prime 69 = 347 := prime_eq (by norm_num) hc
    have := a_gt (q := 383) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 349 = 69 := count_of (by decide) (by decide)
    have hp : prime 70 = 349 := prime_eq (by norm_num) hc
    have := a_gt (q := 367) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 353 = 70 := count_of (by decide) (by decide)
    have hp : prime 71 = 353 := prime_eq (by norm_num) hc
    have := a_gt (q := 359) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 359 = 71 := count_of (by decide) (by decide)
    have hp : prime 72 = 359 := prime_eq (by norm_num) hc
    have := a_gt (q := 401) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 367 = 72 := count_of (by decide) (by decide)
    have hp : prime 73 = 367 := prime_eq (by norm_num) hc
    have := a_gt (q := 397) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 373 = 73 := count_of (by decide) (by decide)
    have hp : prime 74 = 373 := prime_eq (by norm_num) hc
    have := a_gt (q := 379) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 379 = 74 := count_of (by decide) (by decide)
    have hp : prime 75 = 379 := prime_eq (by norm_num) hc
    have := a_gt (q := 409) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 383 = 75 := count_of (by decide) (by decide)
    have hp : prime 76 = 383 := prime_eq (by norm_num) hc
    have := a_gt (q := 419) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 389 = 76 := count_of (by decide) (by decide)
    have hp : prime 77 = 389 := prime_eq (by norm_num) hc
    have := a_gt (q := 419) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 397 = 77 := count_of (by decide) (by decide)
    have hp : prime 78 = 397 := prime_eq (by norm_num) hc
    have := a_gt (q := 421) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 401 = 78 := count_of (by decide) (by decide)
    have hp : prime 79 = 401 := prime_eq (by norm_num) hc
    have := a_gt (q := 419) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 409 = 79 := count_of (by decide) (by decide)
    have hp : prime 80 = 409 := prime_eq (by norm_num) hc
    have := a_gt (q := 421) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 419 = 80 := count_of (by decide) (by decide)
    have hp : prime 81 = 419 := prime_eq (by norm_num) hc
    have := a_gt (q := 449) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 421 = 81 := count_of (by decide) (by decide)
    have hp : prime 82 = 421 := prime_eq (by norm_num) hc
    have := a_gt (q := 433) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 431 = 82 := count_of (by decide) (by decide)
    have hp : prime 83 = 431 := prime_eq (by norm_num) hc
    have := a_gt (q := 443) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 433 = 83 := count_of (by decide) (by decide)
    have hp : prime 84 = 433 := prime_eq (by norm_num) hc
    have := a_gt (q := 457) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 439 = 84 := count_of (by decide) (by decide)
    have hp : prime 85 = 439 := prime_eq (by norm_num) hc
    have := a_gt (q := 457) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 443 = 85 := count_of (by decide) (by decide)
    have hp : prime 86 = 443 := prime_eq (by norm_num) hc
    have := a_gt (q := 467) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 449 = 86 := count_of (by decide) (by decide)
    have hp : prime 87 = 449 := prime_eq (by norm_num) hc
    have := a_gt (q := 467) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 457 = 87 := count_of (by decide) (by decide)
    have hp : prime 88 = 457 := prime_eq (by norm_num) hc
    have := a_gt (q := 541) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 461 = 88 := count_of (by decide) (by decide)
    have hp : prime 89 = 461 := prime_eq (by norm_num) hc
    have := a_gt (q := 479) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 463 = 89 := count_of (by decide) (by decide)
    have hp : prime 90 = 463 := prime_eq (by norm_num) hc
    have := a_gt (q := 487) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 467 = 90 := count_of (by decide) (by decide)
    have hp : prime 91 = 467 := prime_eq (by norm_num) hc
    have := a_gt (q := 491) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 479 = 91 := count_of (by decide) (by decide)
    have hp : prime 92 = 479 := prime_eq (by norm_num) hc
    have := a_gt (q := 491) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 487 = 92 := count_of (by decide) (by decide)
    have hp : prime 93 = 487 := prime_eq (by norm_num) hc
    have := a_gt (q := 541) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 491 = 93 := count_of (by decide) (by decide)
    have hp : prime 94 = 491 := prime_eq (by norm_num) hc
    have := a_gt (q := 503) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 499 = 94 := count_of (by decide) (by decide)
    have hp : prime 95 = 499 := prime_eq (by norm_num) hc
    have := a_gt (q := 541) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 503 = 95 := count_of (by decide) (by decide)
    have hp : prime 96 = 503 := prime_eq (by norm_num) hc
    have := a_gt (q := 557) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 509 = 96 := count_of (by decide) (by decide)
    have hp : prime 97 = 509 := prime_eq (by norm_num) hc
    have := a_gt (q := 557) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 521 = 97 := count_of (by decide) (by decide)
    have hp : prime 98 = 521 := prime_eq (by norm_num) hc
    have := a_gt (q := 563) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 523 = 98 := count_of (by decide) (by decide)
    have hp : prime 99 = 523 := prime_eq (by norm_num) hc
    have := a_gt (q := 547) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
  · have hc : Nat.count Nat.Prime 541 = 99 := count_of (by decide) (by decide)
    have hp : prime 100 = 541 := prime_eq (by norm_num) hc
    have := a_gt (q := 619) hp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [this, false_iff]
    omega
