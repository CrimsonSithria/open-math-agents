import OMAReductions.R_oeis_a114785_R1
import Mathlib.NumberTheory.LucasPrimality

open OMA.S_oeis_a114785

theorem cast_ne_one {p r : ℕ} (h1 : 1 < r) (h2 : r < p) : ((r : ℕ) : ZMod p) ≠ 1 := by
  intro h
  have h' : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [h]; simp
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (lt_trans h1 h2)] at h'
  omega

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

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem p555555521 : Nat.Prime 555555521 := by
  refine lucas_primality 555555521 (3 : ZMod 555555521) ?_ (fun q hq hd => ?_)
  · rw [show 555555521 - 1 = 555555520 from by norm_num]
    reduce_mod_char
  · have e : 555555521 - 1 = [2 ^ 6, 5 ^ 1, 13 ^ 1, 83 ^ 1, 1609 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (555555521 - 1) / 2 = 277777760 from by norm_num]
      have h2 : (3 : ZMod 555555521) ^ 277777760 = ((555555520 : ℕ) : ZMod 555555521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (555555521 - 1) / 5 = 111111104 from by norm_num]
      have h2 : (3 : ZMod 555555521) ^ 111111104 = ((167274712 : ℕ) : ZMod 555555521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (555555521 - 1) / 13 = 42735040 from by norm_num]
      have h2 : (3 : ZMod 555555521) ^ 42735040 = ((394259477 : ℕ) : ZMod 555555521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (555555521 - 1) / 83 = 6693440 from by norm_num]
      have h2 : (3 : ZMod 555555521) ^ 6693440 = ((37663318 : ℕ) : ZMod 555555521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (555555521 - 1) / 1609 = 345280 from by norm_num]
      have h2 : (3 : ZMod 555555521) ^ 345280 = ((433893397 : ℕ) : ZMod 555555521) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem p3333333127 : Nat.Prime 3333333127 := by
  refine lucas_primality 3333333127 (3 : ZMod 3333333127) ?_ (fun q hq hd => ?_)
  · rw [show 3333333127 - 1 = 3333333126 from by norm_num]
    reduce_mod_char
  · have e : 3333333127 - 1 = [2 ^ 1, 3 ^ 1, 555555521 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3333333127 - 1) / 2 = 1666666563 from by norm_num]
      have h2 : (3 : ZMod 3333333127) ^ 1666666563 = ((3333333126 : ℕ) : ZMod 3333333127) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3333333127 - 1) / 3 = 1111111042 from by norm_num]
      have h2 : (3 : ZMod 3333333127) ^ 1111111042 = ((169962647 : ℕ) : ZMod 3333333127) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (p555555521)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3333333127 - 1) / 555555521 = 6 from by norm_num]
      have h2 : (3 : ZMod 3333333127) ^ 6 = ((729 : ℕ) : ZMod 3333333127) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem p33333333157 : Nat.Prime 33333333157 := by
  refine lucas_primality 33333333157 (5 : ZMod 33333333157) ?_ (fun q hq hd => ?_)
  · rw [show 33333333157 - 1 = 33333333156 from by norm_num]
    reduce_mod_char
  · have e : 33333333157 - 1 = [2 ^ 2, 3 ^ 2, 503 ^ 1, 653 ^ 1, 2819 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333333157 - 1) / 2 = 16666666578 from by norm_num]
      have h2 : (5 : ZMod 33333333157) ^ 16666666578 = ((33333333156 : ℕ) : ZMod 33333333157) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333333157 - 1) / 3 = 11111111052 from by norm_num]
      have h2 : (5 : ZMod 33333333157) ^ 11111111052 = ((10797001158 : ℕ) : ZMod 33333333157) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333333157 - 1) / 503 = 66269052 from by norm_num]
      have h2 : (5 : ZMod 33333333157) ^ 66269052 = ((6143411527 : ℕ) : ZMod 33333333157) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333333157 - 1) / 653 = 51046452 from by norm_num]
      have h2 : (5 : ZMod 33333333157) ^ 51046452 = ((338246965 : ℕ) : ZMod 33333333157) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333333157 - 1) / 2819 = 11824524 from by norm_num]
      have h2 : (5 : ZMod 33333333157) ^ 11824524 = ((4635359109 : ℕ) : ZMod 33333333157) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem p3333333173 : Nat.Prime 3333333173 := by
  refine lucas_primality 3333333173 (2 : ZMod 3333333173) ?_ (fun q hq hd => ?_)
  · rw [show 3333333173 - 1 = 3333333172 from by norm_num]
    reduce_mod_char
  · have e : 3333333173 - 1 = [2 ^ 2, 13 ^ 1, 19 ^ 1, 877 ^ 1, 3847 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3333333173 - 1) / 2 = 1666666586 from by norm_num]
      have h2 : (2 : ZMod 3333333173) ^ 1666666586 = ((3333333172 : ℕ) : ZMod 3333333173) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3333333173 - 1) / 13 = 256410244 from by norm_num]
      have h2 : (2 : ZMod 3333333173) ^ 256410244 = ((2050107053 : ℕ) : ZMod 3333333173) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3333333173 - 1) / 19 = 175438588 from by norm_num]
      have h2 : (2 : ZMod 3333333173) ^ 175438588 = ((2537018902 : ℕ) : ZMod 3333333173) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3333333173 - 1) / 877 = 3800836 from by norm_num]
      have h2 : (2 : ZMod 3333333173) ^ 3800836 = ((1290048964 : ℕ) : ZMod 3333333173) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3333333173 - 1) / 3847 = 866476 from by norm_num]
      have h2 : (2 : ZMod 3333333173) ^ 866476 = ((1674985396 : ℕ) : ZMod 3333333173) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem p33333193 : Nat.Prime 33333193 := by
  refine lucas_primality 33333193 (5 : ZMod 33333193) ?_ (fun q hq hd => ?_)
  · rw [show 33333193 - 1 = 33333192 from by norm_num]
    reduce_mod_char
  · have e : 33333193 - 1 = [2 ^ 3, 3 ^ 2, 17 ^ 1, 113 ^ 1, 241 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333193 - 1) / 2 = 16666596 from by norm_num]
      have h2 : (5 : ZMod 33333193) ^ 16666596 = ((33333192 : ℕ) : ZMod 33333193) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333193 - 1) / 3 = 11111064 from by norm_num]
      have h2 : (5 : ZMod 33333193) ^ 11111064 = ((11937731 : ℕ) : ZMod 33333193) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333193 - 1) / 17 = 1960776 from by norm_num]
      have h2 : (5 : ZMod 33333193) ^ 1960776 = ((25502210 : ℕ) : ZMod 33333193) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333193 - 1) / 113 = 294984 from by norm_num]
      have h2 : (5 : ZMod 33333193) ^ 294984 = ((17287143 : ℕ) : ZMod 33333193) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333193 - 1) / 241 = 138312 from by norm_num]
      have h2 : (5 : ZMod 33333193) ^ 138312 = ((13621899 : ℕ) : ZMod 33333193) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem p16666666619 : Nat.Prime 16666666619 := by
  refine lucas_primality 16666666619 (6 : ZMod 16666666619) ?_ (fun q hq hd => ?_)
  · rw [show 16666666619 - 1 = 16666666618 from by norm_num]
    reduce_mod_char
  · have e : 16666666619 - 1 = [2 ^ 1, 7 ^ 1, 17 ^ 1, 29 ^ 1, 571 ^ 1, 4229 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16666666619 - 1) / 2 = 8333333309 from by norm_num]
      have h2 : (6 : ZMod 16666666619) ^ 8333333309 = ((16666666618 : ℕ) : ZMod 16666666619) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16666666619 - 1) / 7 = 2380952374 from by norm_num]
      have h2 : (6 : ZMod 16666666619) ^ 2380952374 = ((2865605033 : ℕ) : ZMod 16666666619) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16666666619 - 1) / 17 = 980392154 from by norm_num]
      have h2 : (6 : ZMod 16666666619) ^ 980392154 = ((2913499126 : ℕ) : ZMod 16666666619) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16666666619 - 1) / 29 = 574712642 from by norm_num]
      have h2 : (6 : ZMod 16666666619) ^ 574712642 = ((11692833114 : ℕ) : ZMod 16666666619) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16666666619 - 1) / 571 = 29188558 from by norm_num]
      have h2 : (6 : ZMod 16666666619) ^ 29188558 = ((3219338281 : ℕ) : ZMod 16666666619) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (16666666619 - 1) / 4229 = 3941042 from by norm_num]
      have h2 : (6 : ZMod 16666666619) ^ 3941042 = ((6681969948 : ℕ) : ZMod 16666666619) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem p33333333239 : Nat.Prime 33333333239 := by
  refine lucas_primality 33333333239 (13 : ZMod 33333333239) ?_ (fun q hq hd => ?_)
  · rw [show 33333333239 - 1 = 33333333238 from by norm_num]
    reduce_mod_char
  · have e : 33333333239 - 1 = [2 ^ 1, 16666666619 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333333239 - 1) / 2 = 16666666619 from by norm_num]
      have h2 : (13 : ZMod 33333333239) ^ 16666666619 = ((33333333238 : ℕ) : ZMod 33333333239) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (p16666666619)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333333239 - 1) / 16666666619 = 2 from by norm_num]
      have h2 : (13 : ZMod 33333333239) ^ 2 = ((169 : ℕ) : ZMod 33333333239) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem p33333241 : Nat.Prime 33333241 := by
  refine lucas_primality 33333241 (11 : ZMod 33333241) ?_ (fun q hq hd => ?_)
  · rw [show 33333241 - 1 = 33333240 from by norm_num]
    reduce_mod_char
  · have e : 33333241 - 1 = [2 ^ 3, 3 ^ 1, 5 ^ 1, 229 ^ 1, 1213 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333241 - 1) / 2 = 16666620 from by norm_num]
      have h2 : (11 : ZMod 33333241) ^ 16666620 = ((33333240 : ℕ) : ZMod 33333241) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333241 - 1) / 3 = 11111080 from by norm_num]
      have h2 : (11 : ZMod 33333241) ^ 11111080 = ((4396746 : ℕ) : ZMod 33333241) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333241 - 1) / 5 = 6666648 from by norm_num]
      have h2 : (11 : ZMod 33333241) ^ 6666648 = ((31381791 : ℕ) : ZMod 33333241) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333241 - 1) / 229 = 145560 from by norm_num]
      have h2 : (11 : ZMod 33333241) ^ 145560 = ((13912611 : ℕ) : ZMod 33333241) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333241 - 1) / 1213 = 27480 from by norm_num]
      have h2 : (11 : ZMod 33333241) ^ 27480 = ((21913953 : ℕ) : ZMod 33333241) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem p33333281 : Nat.Prime 33333281 := by
  refine lucas_primality 33333281 (3 : ZMod 33333281) ?_ (fun q hq hd => ?_)
  · rw [show 33333281 - 1 = 33333280 from by norm_num]
    reduce_mod_char
  · have e : 33333281 - 1 = [2 ^ 5, 5 ^ 1, 208333 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333281 - 1) / 2 = 16666640 from by norm_num]
      have h2 : (3 : ZMod 33333281) ^ 16666640 = ((33333280 : ℕ) : ZMod 33333281) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333281 - 1) / 5 = 6666656 from by norm_num]
      have h2 : (3 : ZMod 33333281) ^ 6666656 = ((21483696 : ℕ) : ZMod 33333281) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333281 - 1) / 208333 = 160 from by norm_num]
      have h2 : (3 : ZMod 33333281) ^ 160 = ((9053707 : ℕ) : ZMod 33333281) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem p333333293 : Nat.Prime 333333293 := by
  refine lucas_primality 333333293 (2 : ZMod 333333293) ?_ (fun q hq hd => ?_)
  · rw [show 333333293 - 1 = 333333292 from by norm_num]
    reduce_mod_char
  · have e : 333333293 - 1 = [2 ^ 2, 2053 ^ 1, 40591 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (333333293 - 1) / 2 = 166666646 from by norm_num]
      have h2 : (2 : ZMod 333333293) ^ 166666646 = ((333333292 : ℕ) : ZMod 333333293) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (333333293 - 1) / 2053 = 162364 from by norm_num]
      have h2 : (2 : ZMod 333333293) ^ 162364 = ((204784302 : ℕ) : ZMod 333333293) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (333333293 - 1) / 40591 = 8212 from by norm_num]
      have h2 : (2 : ZMod 333333293) ^ 8212 = ((315171564 : ℕ) : ZMod 333333293) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem p333333379 : Nat.Prime 333333379 := by
  refine lucas_primality 333333379 (3 : ZMod 333333379) ?_ (fun q hq hd => ?_)
  · rw [show 333333379 - 1 = 333333378 from by norm_num]
    reduce_mod_char
  · have e : 333333379 - 1 = [2 ^ 1, 3 ^ 2, 7 ^ 2, 19 ^ 1, 19891 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (333333379 - 1) / 2 = 166666689 from by norm_num]
      have h2 : (3 : ZMod 333333379) ^ 166666689 = ((333333378 : ℕ) : ZMod 333333379) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (333333379 - 1) / 3 = 111111126 from by norm_num]
      have h2 : (3 : ZMod 333333379) ^ 111111126 = ((34024831 : ℕ) : ZMod 333333379) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (333333379 - 1) / 7 = 47619054 from by norm_num]
      have h2 : (3 : ZMod 333333379) ^ 47619054 = ((273654306 : ℕ) : ZMod 333333379) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (333333379 - 1) / 19 = 17543862 from by norm_num]
      have h2 : (3 : ZMod 333333379) ^ 17543862 = ((29441646 : ℕ) : ZMod 333333379) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (333333379 - 1) / 19891 = 16758 from by norm_num]
      have h2 : (3 : ZMod 333333379) ^ 16758 = ((310106834 : ℕ) : ZMod 333333379) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem p33333333421 : Nat.Prime 33333333421 := by
  refine lucas_primality 33333333421 (2 : ZMod 33333333421) ?_ (fun q hq hd => ?_)
  · rw [show 33333333421 - 1 = 33333333420 from by norm_num]
    reduce_mod_char
  · have e : 33333333421 - 1 = [2 ^ 2, 3 ^ 1, 5 ^ 1, 31 ^ 1, 47 ^ 1, 381301 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333333421 - 1) / 2 = 16666666710 from by norm_num]
      have h2 : (2 : ZMod 33333333421) ^ 16666666710 = ((33333333420 : ℕ) : ZMod 33333333421) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333333421 - 1) / 3 = 11111111140 from by norm_num]
      have h2 : (2 : ZMod 33333333421) ^ 11111111140 = ((1173437700 : ℕ) : ZMod 33333333421) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333333421 - 1) / 5 = 6666666684 from by norm_num]
      have h2 : (2 : ZMod 33333333421) ^ 6666666684 = ((8349623552 : ℕ) : ZMod 33333333421) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333333421 - 1) / 31 = 1075268820 from by norm_num]
      have h2 : (2 : ZMod 33333333421) ^ 1075268820 = ((26540637205 : ℕ) : ZMod 33333333421) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333333421 - 1) / 47 = 709219860 from by norm_num]
      have h2 : (2 : ZMod 33333333421) ^ 709219860 = ((21284966462 : ℕ) : ZMod 33333333421) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333333421 - 1) / 381301 = 87420 from by norm_num]
      have h2 : (2 : ZMod 33333333421) ^ 87420 = ((7797560087 : ℕ) : ZMod 33333333421) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem p456692107 : Nat.Prime 456692107 := by
  refine lucas_primality 456692107 (2 : ZMod 456692107) ?_ (fun q hq hd => ?_)
  · rw [show 456692107 - 1 = 456692106 from by norm_num]
    reduce_mod_char
  · have e : 456692107 - 1 = [2 ^ 1, 3 ^ 1, 13 ^ 1, 509 ^ 1, 11503 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (456692107 - 1) / 2 = 228346053 from by norm_num]
      have h2 : (2 : ZMod 456692107) ^ 228346053 = ((456692106 : ℕ) : ZMod 456692107) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (456692107 - 1) / 3 = 152230702 from by norm_num]
      have h2 : (2 : ZMod 456692107) ^ 152230702 = ((325906718 : ℕ) : ZMod 456692107) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (456692107 - 1) / 13 = 35130162 from by norm_num]
      have h2 : (2 : ZMod 456692107) ^ 35130162 = ((111792168 : ℕ) : ZMod 456692107) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (456692107 - 1) / 509 = 897234 from by norm_num]
      have h2 : (2 : ZMod 456692107) ^ 897234 = ((378919605 : ℕ) : ZMod 456692107) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (456692107 - 1) / 11503 = 39702 from by norm_num]
      have h2 : (2 : ZMod 456692107) ^ 39702 = ((427072055 : ℕ) : ZMod 456692107) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem p42929058059 : Nat.Prime 42929058059 := by
  refine lucas_primality 42929058059 (2 : ZMod 42929058059) ?_ (fun q hq hd => ?_)
  · rw [show 42929058059 - 1 = 42929058058 from by norm_num]
    reduce_mod_char
  · have e : 42929058059 - 1 = [2 ^ 1, 47 ^ 1, 456692107 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (42929058059 - 1) / 2 = 21464529029 from by norm_num]
      have h2 : (2 : ZMod 42929058059) ^ 21464529029 = ((42929058058 : ℕ) : ZMod 42929058059) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (42929058059 - 1) / 47 = 913384214 from by norm_num]
      have h2 : (2 : ZMod 42929058059) ^ 913384214 = ((42064381269 : ℕ) : ZMod 42929058059) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (p456692107)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (42929058059 - 1) / 456692107 = 94 from by norm_num]
      have h2 : (2 : ZMod 42929058059) ^ 94 = ((23740641493 : ℕ) : ZMod 42929058059) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem p294922628865331 : Nat.Prime 294922628865331 := by
  refine lucas_primality 294922628865331 (2 : ZMod 294922628865331) ?_ (fun q hq hd => ?_)
  · rw [show 294922628865331 - 1 = 294922628865330 from by norm_num]
    reduce_mod_char
  · have e : 294922628865331 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 1, 229 ^ 1, 42929058059 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (294922628865331 - 1) / 2 = 147461314432665 from by norm_num]
      have h2 : (2 : ZMod 294922628865331) ^ 147461314432665 = ((294922628865330 : ℕ) : ZMod 294922628865331) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (294922628865331 - 1) / 3 = 98307542955110 from by norm_num]
      have h2 : (2 : ZMod 294922628865331) ^ 98307542955110 = ((158946381928635 : ℕ) : ZMod 294922628865331) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (294922628865331 - 1) / 5 = 58984525773066 from by norm_num]
      have h2 : (2 : ZMod 294922628865331) ^ 58984525773066 = ((208496078165903 : ℕ) : ZMod 294922628865331) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (294922628865331 - 1) / 229 = 1287871741770 from by norm_num]
      have h2 : (2 : ZMod 294922628865331) ^ 1287871741770 = ((98577298184062 : ℕ) : ZMod 294922628865331) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (p42929058059)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (294922628865331 - 1) / 42929058059 = 6870 from by norm_num]
      have h2 : (2 : ZMod 294922628865331) ^ 6870 = ((280662680572021 : ℕ) : ZMod 294922628865331) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem p79452047 : Nat.Prime 79452047 := by
  refine lucas_primality 79452047 (5 : ZMod 79452047) ?_ (fun q hq hd => ?_)
  · rw [show 79452047 - 1 = 79452046 from by norm_num]
    reduce_mod_char
  · have e : 79452047 - 1 = [2 ^ 1, 43 ^ 1, 923861 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (79452047 - 1) / 2 = 39726023 from by norm_num]
      have h2 : (5 : ZMod 79452047) ^ 39726023 = ((79452046 : ℕ) : ZMod 79452047) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (79452047 - 1) / 43 = 1847722 from by norm_num]
      have h2 : (5 : ZMod 79452047) ^ 1847722 = ((55783250 : ℕ) : ZMod 79452047) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (79452047 - 1) / 923861 = 86 from by norm_num]
      have h2 : (5 : ZMod 79452047) ^ 86 = ((7685403 : ℕ) : ZMod 79452047) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem p541123261982431 : Nat.Prime 541123261982431 := by
  refine lucas_primality 541123261982431 (3 : ZMod 541123261982431) ?_ (fun q hq hd => ?_)
  · rw [show 541123261982431 - 1 = 541123261982430 from by norm_num]
    reduce_mod_char
  · have e : 541123261982431 - 1 = [2 ^ 1, 3 ^ 1, 5 ^ 1, 131 ^ 1, 1733 ^ 1, 79452047 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (541123261982431 - 1) / 2 = 270561630991215 from by norm_num]
      have h2 : (3 : ZMod 541123261982431) ^ 270561630991215 = ((541123261982430 : ℕ) : ZMod 541123261982431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (541123261982431 - 1) / 3 = 180374420660810 from by norm_num]
      have h2 : (3 : ZMod 541123261982431) ^ 180374420660810 = ((437938069578292 : ℕ) : ZMod 541123261982431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (541123261982431 - 1) / 5 = 108224652396486 from by norm_num]
      have h2 : (3 : ZMod 541123261982431) ^ 108224652396486 = ((241249890669230 : ℕ) : ZMod 541123261982431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (541123261982431 - 1) / 131 = 4130711923530 from by norm_num]
      have h2 : (3 : ZMod 541123261982431) ^ 4130711923530 = ((295923535495083 : ℕ) : ZMod 541123261982431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (541123261982431 - 1) / 1733 = 312246544710 from by norm_num]
      have h2 : (3 : ZMod 541123261982431) ^ 312246544710 = ((442514849171353 : ℕ) : ZMod 541123261982431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (p79452047)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (541123261982431 - 1) / 79452047 = 6810690 from by norm_num]
      have h2 : (3 : ZMod 541123261982431) ^ 6810690 = ((515045479591260 : ℕ) : ZMod 541123261982431) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem p3333333333333333333333333333333333443 : Nat.Prime 3333333333333333333333333333333333443 := by
  refine lucas_primality 3333333333333333333333333333333333443 (2 : ZMod 3333333333333333333333333333333333443) ?_ (fun q hq hd => ?_)
  · rw [show 3333333333333333333333333333333333443 - 1 = 3333333333333333333333333333333333442 from by norm_num]
    reduce_mod_char
  · have e : 3333333333333333333333333333333333443 - 1 = [2 ^ 1, 7 ^ 1, 71 ^ 1, 21013 ^ 1, 294922628865331 ^ 1, 541123261982431 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3333333333333333333333333333333333443 - 1) / 2 = 1666666666666666666666666666666666721 from by norm_num]
      have h2 : (2 : ZMod 3333333333333333333333333333333333443) ^ 1666666666666666666666666666666666721 = ((3333333333333333333333333333333333442 : ℕ) : ZMod 3333333333333333333333333333333333443) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3333333333333333333333333333333333443 - 1) / 7 = 476190476190476190476190476190476206 from by norm_num]
      have h2 : (2 : ZMod 3333333333333333333333333333333333443) ^ 476190476190476190476190476190476206 = ((2796359464479333703406387528460219327 : ℕ) : ZMod 3333333333333333333333333333333333443) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3333333333333333333333333333333333443 - 1) / 71 = 46948356807511737089201877934272302 from by norm_num]
      have h2 : (2 : ZMod 3333333333333333333333333333333333443) ^ 46948356807511737089201877934272302 = ((1753577369732603318589706548136863130 : ℕ) : ZMod 3333333333333333333333333333333333443) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3333333333333333333333333333333333443 - 1) / 21013 = 158631957994257523120607877663034 from by norm_num]
      have h2 : (2 : ZMod 3333333333333333333333333333333333443) ^ 158631957994257523120607877663034 = ((1619569529789361445818469382542839402 : ℕ) : ZMod 3333333333333333333333333333333333443) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (p294922628865331)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3333333333333333333333333333333333443 - 1) / 294922628865331 = 11302399365412601667382 from by norm_num]
      have h2 : (2 : ZMod 3333333333333333333333333333333333443) ^ 11302399365412601667382 = ((2593969035962974086997081316184962000 : ℕ) : ZMod 3333333333333333333333333333333333443) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (p541123261982431)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (3333333333333333333333333333333333443 - 1) / 541123261982431 = 6160025945145117101182 from by norm_num]
      have h2 : (2 : ZMod 3333333333333333333333333333333333443) ^ 6160025945145117101182 = ((1619743102736905928039427134785989934 : ℕ) : ZMod 3333333333333333333333333333333333443) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem p33333523 : Nat.Prime 33333523 := by
  refine lucas_primality 33333523 (3 : ZMod 33333523) ?_ (fun q hq hd => ?_)
  · rw [show 33333523 - 1 = 33333522 from by norm_num]
    reduce_mod_char
  · have e : 33333523 - 1 = [2 ^ 1, 3 ^ 1, 37 ^ 1, 150151 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333523 - 1) / 2 = 16666761 from by norm_num]
      have h2 : (3 : ZMod 33333523) ^ 16666761 = ((33333522 : ℕ) : ZMod 33333523) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333523 - 1) / 3 = 11111174 from by norm_num]
      have h2 : (3 : ZMod 33333523) ^ 11111174 = ((19241668 : ℕ) : ZMod 33333523) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333523 - 1) / 37 = 900906 from by norm_num]
      have h2 : (3 : ZMod 33333523) ^ 900906 = ((28175340 : ℕ) : ZMod 33333523) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (33333523 - 1) / 150151 = 222 from by norm_num]
      have h2 : (3 : ZMod 33333523) ^ 222 = ((21845032 : ℕ) : ZMod 33333523) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact cast_ne_one (by norm_num) (by norm_num)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem OMA.solution : OMA.R_oeis_a114785_R1.H1 := by
  intro n hlo hhi
  interval_cases n

  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 7 = 3 := count_of (by decide) (by decide)
    rw [show prime 4 = 7 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 7 = 37 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 11 = 4 := count_of (by decide) (by decide)
    rw [show prime 5 = 11 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 11 = 311 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 13 = 5 := count_of (by decide) (by decide)
    rw [show prime 6 = 13 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 13 = 313 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 17 = 6 := count_of (by decide) (by decide)
    rw [show prime 7 = 17 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 17 = 317 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 19 = 7 := count_of (by decide) (by decide)
    rw [show prime 8 = 19 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 19 = 3319 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 23 = 8 := count_of (by decide) (by decide)
    rw [show prime 9 = 23 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 23 = 3323 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 29 = 9 := count_of (by decide) (by decide)
    rw [show prime 10 = 29 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 29 = 3329 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 31 = 10 := count_of (by decide) (by decide)
    rw [show prime 11 = 31 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 31 = 331 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 37 = 11 := count_of (by decide) (by decide)
    rw [show prime 12 = 37 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 37 = 337 := by decide
    rw [hval]
    norm_num
  · refine ⟨4, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 41 = 12 := count_of (by decide) (by decide)
    rw [show prime 13 = 41 from prime_eq (by norm_num) hc]
    have hval : prefixed 4 41 = 333341 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 43 = 13 := count_of (by decide) (by decide)
    rw [show prime 14 = 43 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 43 = 3343 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 47 = 14 := count_of (by decide) (by decide)
    rw [show prime 15 = 47 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 47 = 347 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 53 = 15 := count_of (by decide) (by decide)
    rw [show prime 16 = 53 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 53 = 353 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 59 = 16 := count_of (by decide) (by decide)
    rw [show prime 17 = 59 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 59 = 359 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 61 = 17 := count_of (by decide) (by decide)
    rw [show prime 18 = 61 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 61 = 3361 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 67 = 18 := count_of (by decide) (by decide)
    rw [show prime 19 = 67 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 67 = 367 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 71 = 19 := count_of (by decide) (by decide)
    rw [show prime 20 = 71 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 71 = 3371 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 73 = 20 := count_of (by decide) (by decide)
    rw [show prime 21 = 73 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 73 = 373 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 79 = 21 := count_of (by decide) (by decide)
    rw [show prime 22 = 79 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 79 = 379 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 83 = 22 := count_of (by decide) (by decide)
    rw [show prime 23 = 83 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 83 = 383 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 89 = 23 := count_of (by decide) (by decide)
    rw [show prime 24 = 89 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 89 = 389 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 97 = 24 := count_of (by decide) (by decide)
    rw [show prime 25 = 97 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 97 = 397 := by decide
    rw [hval]
    norm_num
  · refine ⟨3, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 101 = 25 := count_of (by decide) (by decide)
    rw [show prime 26 = 101 from prime_eq (by norm_num) hc]
    have hval : prefixed 3 101 = 333101 := by decide
    rw [hval]
    norm_num
  · refine ⟨3, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 103 = 26 := count_of (by decide) (by decide)
    rw [show prime 27 = 103 from prime_eq (by norm_num) hc]
    have hval : prefixed 3 103 = 333103 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 107 = 27 := count_of (by decide) (by decide)
    rw [show prime 28 = 107 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 107 = 33107 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 109 = 28 := count_of (by decide) (by decide)
    rw [show prime 29 = 109 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 109 = 3109 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 113 = 29 := count_of (by decide) (by decide)
    rw [show prime 30 = 113 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 113 = 33113 := by decide
    rw [hval]
    norm_num
  · refine ⟨7, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 127 = 30 := count_of (by decide) (by decide)
    rw [show prime 31 = 127 from prime_eq (by norm_num) hc]
    have hval : prefixed 7 127 = 3333333127 := by decide
    rw [hval]
    exact p3333333127
  · refine ⟨3, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 131 = 31 := count_of (by decide) (by decide)
    rw [show prime 32 = 131 from prime_eq (by norm_num) hc]
    have hval : prefixed 3 131 = 333131 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 137 = 32 := count_of (by decide) (by decide)
    rw [show prime 33 = 137 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 137 = 3137 := by decide
    rw [hval]
    norm_num
  · refine ⟨3, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 139 = 33 := count_of (by decide) (by decide)
    rw [show prime 34 = 139 from prime_eq (by norm_num) hc]
    have hval : prefixed 3 139 = 333139 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 149 = 34 := count_of (by decide) (by decide)
    rw [show prime 35 = 149 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 149 = 33149 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 151 = 35 := count_of (by decide) (by decide)
    rw [show prime 36 = 151 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 151 = 33151 := by decide
    rw [hval]
    norm_num
  · refine ⟨8, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 157 = 36 := count_of (by decide) (by decide)
    rw [show prime 37 = 157 from prime_eq (by norm_num) hc]
    have hval : prefixed 8 157 = 33333333157 := by decide
    rw [hval]
    exact p33333333157
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 163 = 37 := count_of (by decide) (by decide)
    rw [show prime 38 = 163 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 163 = 3163 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 167 = 38 := count_of (by decide) (by decide)
    rw [show prime 39 = 167 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 167 = 3167 := by decide
    rw [hval]
    norm_num
  · refine ⟨7, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 173 = 39 := count_of (by decide) (by decide)
    rw [show prime 40 = 173 from prime_eq (by norm_num) hc]
    have hval : prefixed 7 173 = 3333333173 := by decide
    rw [hval]
    exact p3333333173
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 179 = 40 := count_of (by decide) (by decide)
    rw [show prime 41 = 179 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 179 = 33179 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 181 = 41 := count_of (by decide) (by decide)
    rw [show prime 42 = 181 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 181 = 3181 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 191 = 42 := count_of (by decide) (by decide)
    rw [show prime 43 = 191 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 191 = 3191 := by decide
    rw [hval]
    norm_num
  · refine ⟨5, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 193 = 43 := count_of (by decide) (by decide)
    rw [show prime 44 = 193 from prime_eq (by norm_num) hc]
    have hval : prefixed 5 193 = 33333193 := by decide
    rw [hval]
    exact p33333193
  · refine ⟨3, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 197 = 44 := count_of (by decide) (by decide)
    rw [show prime 45 = 197 from prime_eq (by norm_num) hc]
    have hval : prefixed 3 197 = 333197 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 199 = 45 := count_of (by decide) (by decide)
    rw [show prime 46 = 199 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 199 = 33199 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 211 = 46 := count_of (by decide) (by decide)
    rw [show prime 47 = 211 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 211 = 33211 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 223 = 47 := count_of (by decide) (by decide)
    rw [show prime 48 = 223 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 223 = 33223 := by decide
    rw [hval]
    norm_num
  · refine ⟨3, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 227 = 48 := count_of (by decide) (by decide)
    rw [show prime 49 = 227 from prime_eq (by norm_num) hc]
    have hval : prefixed 3 227 = 333227 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 229 = 49 := count_of (by decide) (by decide)
    rw [show prime 50 = 229 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 229 = 3229 := by decide
    rw [hval]
    norm_num
  · refine ⟨3, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 233 = 50 := count_of (by decide) (by decide)
    rw [show prime 51 = 233 from prime_eq (by norm_num) hc]
    have hval : prefixed 3 233 = 333233 := by decide
    rw [hval]
    norm_num
  · refine ⟨8, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 239 = 51 := count_of (by decide) (by decide)
    rw [show prime 52 = 239 from prime_eq (by norm_num) hc]
    have hval : prefixed 8 239 = 33333333239 := by decide
    rw [hval]
    exact p33333333239
  · refine ⟨5, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 241 = 52 := count_of (by decide) (by decide)
    rw [show prime 53 = 241 from prime_eq (by norm_num) hc]
    have hval : prefixed 5 241 = 33333241 := by decide
    rw [hval]
    exact p33333241
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 251 = 53 := count_of (by decide) (by decide)
    rw [show prime 54 = 251 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 251 = 3251 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 257 = 54 := count_of (by decide) (by decide)
    rw [show prime 55 = 257 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 257 = 3257 := by decide
    rw [hval]
    norm_num
  · refine ⟨4, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 263 = 55 := count_of (by decide) (by decide)
    rw [show prime 56 = 263 from prime_eq (by norm_num) hc]
    have hval : prefixed 4 263 = 3333263 := by decide
    rw [hval]
    norm_num
  · refine ⟨3, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 269 = 56 := count_of (by decide) (by decide)
    rw [show prime 57 = 269 from prime_eq (by norm_num) hc]
    have hval : prefixed 3 269 = 333269 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 271 = 57 := count_of (by decide) (by decide)
    rw [show prime 58 = 271 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 271 = 3271 := by decide
    rw [hval]
    norm_num
  · refine ⟨4, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 277 = 58 := count_of (by decide) (by decide)
    rw [show prime 59 = 277 from prime_eq (by norm_num) hc]
    have hval : prefixed 4 277 = 3333277 := by decide
    rw [hval]
    norm_num
  · refine ⟨5, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 281 = 59 := count_of (by decide) (by decide)
    rw [show prime 60 = 281 from prime_eq (by norm_num) hc]
    have hval : prefixed 5 281 = 33333281 := by decide
    rw [hval]
    exact p33333281
  · refine ⟨3, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 283 = 60 := count_of (by decide) (by decide)
    rw [show prime 61 = 283 from prime_eq (by norm_num) hc]
    have hval : prefixed 3 283 = 333283 := by decide
    rw [hval]
    norm_num
  · refine ⟨6, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 293 = 61 := count_of (by decide) (by decide)
    rw [show prime 62 = 293 from prime_eq (by norm_num) hc]
    have hval : prefixed 6 293 = 333333293 := by decide
    rw [hval]
    exact p333333293
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 307 = 62 := count_of (by decide) (by decide)
    rw [show prime 63 = 307 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 307 = 3307 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 311 = 63 := count_of (by decide) (by decide)
    rw [show prime 64 = 311 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 311 = 33311 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 313 = 64 := count_of (by decide) (by decide)
    rw [show prime 65 = 313 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 313 = 3313 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 317 = 65 := count_of (by decide) (by decide)
    rw [show prime 66 = 317 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 317 = 33317 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 331 = 66 := count_of (by decide) (by decide)
    rw [show prime 67 = 331 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 331 = 3331 := by decide
    rw [hval]
    norm_num
  · refine ⟨3, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 337 = 67 := count_of (by decide) (by decide)
    rw [show prime 68 = 337 from prime_eq (by norm_num) hc]
    have hval : prefixed 3 337 = 333337 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 347 = 68 := count_of (by decide) (by decide)
    rw [show prime 69 = 347 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 347 = 3347 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 349 = 69 := count_of (by decide) (by decide)
    rw [show prime 70 = 349 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 349 = 33349 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 353 = 70 := count_of (by decide) (by decide)
    rw [show prime 71 = 353 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 353 = 33353 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 359 = 71 := count_of (by decide) (by decide)
    rw [show prime 72 = 359 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 359 = 3359 := by decide
    rw [hval]
    norm_num
  · refine ⟨3, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 367 = 72 := count_of (by decide) (by decide)
    rw [show prime 73 = 367 from prime_eq (by norm_num) hc]
    have hval : prefixed 3 367 = 333367 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 373 = 73 := count_of (by decide) (by decide)
    rw [show prime 74 = 373 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 373 = 3373 := by decide
    rw [hval]
    norm_num
  · refine ⟨6, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 379 = 74 := count_of (by decide) (by decide)
    rw [show prime 75 = 379 from prime_eq (by norm_num) hc]
    have hval : prefixed 6 379 = 333333379 := by decide
    rw [hval]
    exact p333333379
  · refine ⟨3, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 383 = 75 := count_of (by decide) (by decide)
    rw [show prime 76 = 383 from prime_eq (by norm_num) hc]
    have hval : prefixed 3 383 = 333383 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 389 = 76 := count_of (by decide) (by decide)
    rw [show prime 77 = 389 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 389 = 3389 := by decide
    rw [hval]
    norm_num
  · refine ⟨3, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 397 = 77 := count_of (by decide) (by decide)
    rw [show prime 78 = 397 from prime_eq (by norm_num) hc]
    have hval : prefixed 3 397 = 333397 := by decide
    rw [hval]
    norm_num
  · refine ⟨4, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 401 = 78 := count_of (by decide) (by decide)
    rw [show prime 79 = 401 from prime_eq (by norm_num) hc]
    have hval : prefixed 4 401 = 3333401 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 409 = 79 := count_of (by decide) (by decide)
    rw [show prime 80 = 409 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 409 = 33409 := by decide
    rw [hval]
    norm_num
  · refine ⟨3, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 419 = 80 := count_of (by decide) (by decide)
    rw [show prime 81 = 419 from prime_eq (by norm_num) hc]
    have hval : prefixed 3 419 = 333419 := by decide
    rw [hval]
    norm_num
  · refine ⟨8, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 421 = 81 := count_of (by decide) (by decide)
    rw [show prime 82 = 421 from prime_eq (by norm_num) hc]
    have hval : prefixed 8 421 = 33333333421 := by decide
    rw [hval]
    exact p33333333421
  · refine ⟨4, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 431 = 82 := count_of (by decide) (by decide)
    rw [show prime 83 = 431 from prime_eq (by norm_num) hc]
    have hval : prefixed 4 431 = 3333431 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 433 = 83 := count_of (by decide) (by decide)
    rw [show prime 84 = 433 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 433 = 3433 := by decide
    rw [hval]
    norm_num
  · refine ⟨3, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 439 = 84 := count_of (by decide) (by decide)
    rw [show prime 85 = 439 from prime_eq (by norm_num) hc]
    have hval : prefixed 3 439 = 333439 := by decide
    rw [hval]
    norm_num
  · refine ⟨34, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 443 = 85 := count_of (by decide) (by decide)
    rw [show prime 86 = 443 from prime_eq (by norm_num) hc]
    have hval : prefixed 34 443 = 3333333333333333333333333333333333443 := by decide
    rw [hval]
    exact p3333333333333333333333333333333333443
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 449 = 86 := count_of (by decide) (by decide)
    rw [show prime 87 = 449 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 449 = 3449 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 457 = 87 := count_of (by decide) (by decide)
    rw [show prime 88 = 457 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 457 = 3457 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 461 = 88 := count_of (by decide) (by decide)
    rw [show prime 89 = 461 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 461 = 3461 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 463 = 89 := count_of (by decide) (by decide)
    rw [show prime 90 = 463 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 463 = 3463 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 467 = 90 := count_of (by decide) (by decide)
    rw [show prime 91 = 467 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 467 = 3467 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 479 = 91 := count_of (by decide) (by decide)
    rw [show prime 92 = 479 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 479 = 33479 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 487 = 92 := count_of (by decide) (by decide)
    rw [show prime 93 = 487 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 487 = 33487 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 491 = 93 := count_of (by decide) (by decide)
    rw [show prime 94 = 491 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 491 = 3491 := by decide
    rw [hval]
    norm_num
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 499 = 94 := count_of (by decide) (by decide)
    rw [show prime 95 = 499 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 499 = 3499 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 503 = 95 := count_of (by decide) (by decide)
    rw [show prime 96 = 503 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 503 = 33503 := by decide
    rw [hval]
    norm_num
  · refine ⟨4, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 509 = 96 := count_of (by decide) (by decide)
    rw [show prime 97 = 509 from prime_eq (by norm_num) hc]
    have hval : prefixed 4 509 = 3333509 := by decide
    rw [hval]
    norm_num
  · refine ⟨2, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 521 = 97 := count_of (by decide) (by decide)
    rw [show prime 98 = 521 from prime_eq (by norm_num) hc]
    have hval : prefixed 2 521 = 33521 := by decide
    rw [hval]
    norm_num
  · refine ⟨5, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 523 = 98 := count_of (by decide) (by decide)
    rw [show prime 99 = 523 from prime_eq (by norm_num) hc]
    have hval : prefixed 5 523 = 33333523 := by decide
    rw [hval]
    exact p33333523
  · refine ⟨1, by decide, ?_⟩
    have hc : Nat.count Nat.Prime 541 = 99 := count_of (by decide) (by decide)
    rw [show prime 100 = 541 from prime_eq (by norm_num) hc]
    have hval : prefixed 1 541 = 3541 := by decide
    rw [hval]
    norm_num
