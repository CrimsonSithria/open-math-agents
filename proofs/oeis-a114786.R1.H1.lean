import OMAReductions.R_oeis_a114786_R1
import Mathlib

namespace OMA.Pratt

/-- `a ^ e % m` by binary exponentiation, structural recursion on a fuel bound. -/
def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModAux f a (e / 2) m
      let h2 := h ^ 2 % m
      if e % 2 = 1 then h2 * a % m else h2

theorem powModAux_eq : ∀ (f a e m : ℕ), e < 2 ^ f → powModAux f a e m = a ^ e % m
  | 0, a, e, m, h => by
    have : e = 0 := by simpa using h
    subst this; simp [powModAux]
  | f + 1, a, e, m, h => by
    unfold powModAux
    by_cases he : e = 0
    · subst he; simp
    · simp only [he, if_false]
      have ih := powModAux_eq f a (e / 2) m (by rw [pow_succ] at h; omega)
      rw [ih, pow_two]
      have hsplit : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
      · have : a ^ e = a ^ (e / 2) * a ^ (e / 2) := by
          rw [← pow_add]; congr 1; omega
        simp only [h0, show (0 : ℕ) ≠ 1 by norm_num, if_false]
        rw [this, Nat.mul_mod]
        simp [Nat.mod_mod]
      · have : a ^ e = a ^ (e / 2) * a ^ (e / 2) * a := by
          rw [← pow_add, ← pow_succ]; congr 1; omega
        simp only [h1, if_true]
        rw [this, Nat.mul_mod (a ^ (e / 2) * a ^ (e / 2)), Nat.mul_mod (a ^ (e / 2))]
        simp

/-- Valid for exponents below 2^1100 (the certificate checker checks p < 2^1100). -/
def powMod (a e m : ℕ) : ℕ := powModAux 1100 a e m

theorem powMod_eq {a e m : ℕ} (h : e < 2 ^ 1100) : powMod a e m = a ^ e % m := powModAux_eq 1100 a e m h

/-- Trial division for small numbers. -/
def primeB (p : ℕ) : Bool :=
  let B := 2 ^ (Nat.log2 p / 2 + 1)
  2 ≤ p && p < B * B && (List.range B).all (fun d => d < 2 || p < d * d || p % d != 0)

theorem primeB_spec {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hB⟩, hall⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm hms hdvd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  have hlt : m < 2 ^ (Nat.log2 p / 2 + 1) := by
    by_contra hc
    have := Nat.mul_le_mul (not_lt.mp hc) (not_lt.mp hc)
    omega
  rcases hall m hlt with (h1 | h1) | h1
  · omega
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hdvd)

/-- Value of a factorization list. -/
def fval (fs : List (ℕ × ℕ)) : ℕ := (fs.map (fun x => x.1 ^ x.2)).prod

/-- One certificate entry, given the list of already certified primes. -/
def entryOk (known : List ℕ) (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  3 ≤ p && p < 2 ^ 1100 && fval fs == p - 1 && powMod a (p - 1) p == 1 &&
    fs.all (fun x => 0 < x.2 && (known.contains x.1 || (decide (x.1 < 1000000000) && primeB x.1)) && powMod a ((p - 1) / x.1) p != 1)

def certOk : List ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | known, (p, a, fs) :: t => entryOk known p a fs && certOk (p :: known) t

theorem prime_of_dvd_fval {r : ℕ} (hr : r.Prime) :
    ∀ fs : List (ℕ × ℕ), (∀ x ∈ fs, x.1.Prime) → r ∣ fval fs → ∃ x ∈ fs, r = x.1
  | [], _, h => by
    simp [fval] at h; exact absurd h hr.one_lt.ne'
  | x :: t, hp, h => by
    simp only [fval, List.map_cons, List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hr).mp h with h1 | h1
    · exact ⟨x, by simp, (Nat.prime_dvd_prime_iff_eq hr (hp x (by simp))).mp (hr.dvd_of_dvd_pow h1)⟩
    · obtain ⟨y, hy, rfl⟩ := prime_of_dvd_fval hr t (fun z hz => hp z (by simp [hz])) h1
      exact ⟨y, by simp [hy], rfl⟩

theorem entry_prime {known : List ℕ} (hk : ∀ q ∈ known, q.Prime) {p a : ℕ} {fs : List (ℕ × ℕ)}
    (h : entryOk known p a fs = true) : p.Prime := by
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hp3, hbig⟩, hval⟩, hpow⟩, hall⟩ := h
  rw [powMod_eq (by omega)] at hpow
  have hfs : ∀ x ∈ fs, x.1.Prime := by
    intro x hx
    rcases (hall x hx).1.2 with h1 | ⟨_, h1⟩
    · exact hk _ h1
    · exact primeB_spec h1
  apply lucas_primality p (a : ZMod p)
  · have : ((a ^ (p - 1) % p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by rw [hpow]
    simpa [ZMod.natCast_mod, Nat.cast_pow] using this
  · intro q hq hqd
    rw [← hval] at hqd
    obtain ⟨x, hx, rfl⟩ := prime_of_dvd_fval hq fs hfs hqd
    have hne := (hall x hx).2
    rw [powMod_eq (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))] at hne
    intro heq
    apply hne
    have h1 : ((a ^ ((p - 1) / x.1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa [Nat.cast_pow] using heq
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    rw [h1]; exact Nat.mod_eq_of_lt (by omega)

theorem certOk_spec : ∀ (cert : List (ℕ × ℕ × List (ℕ × ℕ))) (known : List ℕ), (∀ q ∈ known, q.Prime) →
    certOk known cert = true → ∀ e ∈ cert, e.1.Prime
  | [], _, _, _ => by simp
  | (p, a, fs) :: t, known, hk, h => by
    simp only [certOk, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hp := entry_prime hk h1
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact hp
    · exact certOk_spec t (p :: known) (by intro q hq; rcases List.mem_cons.mp hq with rfl | hq; exacts [hp, hk q hq]) h2 e he


/-- Every prime listed in an accepted certificate is prime. -/
theorem certPrime {cert : List (ℕ × ℕ × List (ℕ × ℕ))} (h : certOk [] cert = true) {p : ℕ}
    (hp : (cert.map (·.1)).contains p = true) : p.Prime := by
  rw [List.contains_iff_mem] at hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hp
  exact certOk_spec cert [] (by simp) h e he

end OMA.Pratt

namespace OMA.A114786H1

open OMA.Pratt

def cert : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (44444444444444411, 2, [(2, 1), (5, 1), (6823, 1), (62081, 1), (10492607, 1)]),
  (44444444413, 2, [(2, 2), (3, 1), (59, 1), (62774639, 1)]),
  (370370369, 3, [(2, 6), (29, 1), (431, 1), (463, 1)]),
  (4444444429, 6, [(2, 2), (3, 1), (370370369, 1)]),
  (111111109, 2, [(2, 2), (3, 1), (53, 1), (174703, 1)]),
  (444444437, 2, [(2, 2), (111111109, 1)]),
  (444444103, 3, [(2, 1), (3, 2), (24691339, 1)]),
  (317968613, 2, [(2, 2), (13, 1), (17, 1), (31, 1), (41, 1), (283, 1)]),
  (444444444444107, 2, [(2, 1), (127, 1), (5503, 1), (317968613, 1)]),
  (221464703407, 3, [(2, 1), (3, 1), (89, 1), (163, 1), (2544343, 1)]),
  (85663287402503, 5, [(2, 1), (2306587, 1), (18569273, 1)]),
  (1157732320042840206797500656731, 2, [(2, 1), (5, 1), (13, 1), (1489, 1), (259213, 1), (269351, 1), (85663287402503, 1)]),
  (6946393920257041240785003940387, 2, [(2, 1), (3, 1), (1157732320042840206797500656731, 1)]),
  (444444444444444444444444444444444444444444444137, 5, [(2, 3), (7, 2), (11, 1), (67, 1), (221464703407, 1), (6946393920257041240785003940387, 1)]),
  (4357298474945531, 2, [(2, 1), (5, 1), (97, 1), (151, 1), (22777, 1), (1306087, 1)]),
  (444444444444444163, 2, [(2, 1), (3, 1), (17, 1), (4357298474945531, 1)]),
  (60633621343, 3, [(2, 1), (3, 2), (7, 1), (1193, 1), (403369, 1)]),
  (444444444444191, 7, [(2, 1), (5, 1), (733, 1), (60633621343, 1)]),
  (661375661, 12, [(2, 2), (5, 1), (11, 1), (751, 1), (4003, 1)]),
  (444444444193, 5, [(2, 5), (3, 1), (7, 1), (661375661, 1)]),
  (444444197, 2, [(2, 2), (7, 1), (15873007, 1)]),
  (444444199, 6, [(2, 1), (3, 1), (11, 1), (29, 1), (232207, 1)]),
  (2786096783, 5, [(2, 1), (7, 2), (17, 1), (467, 1), (3581, 1)]),
  (837879646709836529, 3, [(2, 4), (7, 1), (223, 1), (12041, 1), (2786096783, 1)]),
  (176995895023, 3, [(2, 1), (3, 2), (263, 1), (37388233, 1)]),
  (12630191664300899411, 2, [(2, 1), (5, 1), (53, 1), (134639, 1), (176995895023, 1)]),
  (444444444444444444444444444444444444444444223, 5, [(2, 1), (3, 1), (37, 1), (139, 1), (1361, 1), (837879646709836529, 1), (12630191664300899411, 1)]),
  (127555871, 7, [(2, 1), (5, 1), (13, 1), (981199, 1)]),
  (82304526748971193, 11, [(2, 3), (3, 1), (379, 1), (70937, 1), (127555871, 1)]),
  (7407407407407407371, 2, [(2, 1), (3, 2), (5, 1), (82304526748971193, 1)]),
  (44444444444444444227, 2, [(2, 1), (3, 1), (7407407407407407371, 1)]),
  (312489043, 3, [(2, 1), (3, 1), (52081507, 1)]),
  (55555555555555555555529, 3, [(2, 3), (11, 1), (224449, 1), (9001033, 1), (312489043, 1)]),
  (444444444444444444444233, 3, [(2, 3), (55555555555555555555529, 1)]),
  (444444239, 7, [(2, 1), (7, 1), (19, 1), (71, 1), (101, 1), (233, 1)]),
  (444444251, 2, [(2, 1), (5, 3), (83, 1), (21419, 1)]),
  (4444444444277, 2, [(2, 2), (64591, 1), (17202259, 1)]),
  (444444313, 7, [(2, 3), (3, 1), (13, 3), (8429, 1)]),
  (199381121, 3, [(2, 7), (5, 1), (311533, 1)]),
  (44444444444353, 5, [(2, 6), (3, 4), (43, 1), (199381121, 1)]),
  (1194235901, 3, [(2, 2), (5, 2), (11, 1), (13, 1), (23, 1), (3631, 1)]),
  (444444444444359, 7, [(2, 1), (317, 1), (587, 1), (1194235901, 1)]),
  (74074074074074074061, 6, [(2, 2), (3, 2), (5, 1), (397, 1), (21783197, 1), (47586263, 1)]),
  (444444444444444444367, 5, [(2, 1), (3, 1), (74074074074074074061, 1)]),
  (444444444444379, 13, [(2, 1), (3, 1), (7, 1), (29, 1), (6689, 1), (54551789, 1)]),
  (1729662281, 6, [(2, 3), (5, 1), (17, 1), (2543621, 1)]),
  (3459324563, 2, [(2, 1), (1729662281, 1)]),
  (747214105609, 14, [(2, 3), (3, 3), (3459324563, 1)]),
  (444444444444444419, 2, [(2, 1), (13, 1), (22877, 1), (747214105609, 1)]),
  (9561604050301, 2, [(2, 2), (3, 1), (5, 2), (331, 1), (347, 1), (277493, 1)]),
  (2688239016320459193901, 14, [(2, 2), (3, 2), (5, 2), (7, 2), (11, 1), (61, 1), (1601, 1), (58913, 1), (963173, 1)]),
  (1204331079311565718867649, 3, [(2, 6), (7, 1), (2688239016320459193901, 1)]),
  (8028302206258124902589770822609, 19, [(2, 4), (3, 3), (13, 1), (1187, 1), (1204331079311565718867649, 1)]),
  (44444444444444444444444444444444444444444444444444431, 6, [(2, 1), (3, 2), (5, 1), (6433103, 1), (9561604050301, 1), (8028302206258124902589770822609, 1)]),
  (2448989353, 5, [(2, 3), (3, 2), (193, 1), (176237, 1)]),
  (14693936119, 6, [(2, 1), (3, 1), (2448989353, 1)]),
  (275908007, 5, [(2, 1), (11, 1), (19, 1), (660067, 1)]),
  (4059649956478082281296450011533, 2, [(2, 2), (3, 2), (11, 2), (19, 1), (43, 1), (683, 1), (3313, 1), (3889, 1), (469823, 1), (275908007, 1)]),
  (9259259259259259259259259259259259259259259259259, 2, [(2, 1), (3, 1), (25870109, 1), (14693936119, 1), (4059649956478082281296450011533, 1)]),
  (444444444444444444444444444444444444444444444444433, 5, [(2, 4), (3, 1), (9259259259259259259259259259259259259259259259259, 1)]),
  (47281323877, 2, [(2, 2), (3, 1), (31, 1), (6659, 1), (19087, 1)]),
  (4444444444439, 17, [(2, 1), (47, 1), (47281323877, 1)]),
  (123251371171504283, 5, [(2, 1), (7, 1), (37, 1), (647, 1), (1091, 1), (5279, 1), (63853, 1)]),
  (444444444444444444499, 2, [(2, 1), (3, 1), (601, 1), (123251371171504283, 1)]),
  (490769207, 5, [(2, 1), (47, 1), (83, 1), (62903, 1)]),
  (38857146101, 10, [(2, 2), (5, 2), (53, 1), (7331537, 1)]),
  (2176842533, 2, [(2, 2), (3259, 1), (166987, 1)]),
  (4353685067, 2, [(2, 1), (2176842533, 1)]),
  (156732662413, 2, [(2, 2), (3, 2), (4353685067, 1)]),
  (444444444444444444444444444444444444509, 2, [(2, 2), (29, 1), (59, 1), (21727, 1), (490769207, 1), (38857146101, 1), (156732662413, 1)]),
  (444444444444521, 3, [(2, 3), (5, 1), (13, 1), (95003, 1), (8996567, 1)]),
  (1364611543, 6, [(2, 1), (3, 1), (7, 1), (131, 1), (248021, 1)]),
  (8816318281, 38, [(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (47, 1), (67, 1), (101, 1)]),
  (979028123335527668987, 2, [(2, 1), (11, 1), (10831, 1), (466033, 1), (8816318281, 1)]),
  (444444444444444444444444444444444444444541, 13, [(2, 2), (3, 1), (5, 1), (157, 1), (35315257, 1), (1364611543, 1), (979028123335527668987, 1)])]

set_option maxRecDepth 100000 in
theorem cert_ok : certOk [] cert = true := by decide +kernel

/-- Primality of a witness: trial division below 10^9, otherwise membership in the Pratt certificate. -/
def good (x : ℕ) : Bool := (decide (x < 1000000000) && primeB x) || (cert.map (·.1)).contains x

theorem good_spec {x : ℕ} (h : good x = true) : x.Prime := by
  unfold good at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact primeB_spec (Bool.and_eq_true_iff.mp h).2
  · exact certPrime cert_ok h

open OMA.S_oeis_a114786

/-- The first 100 primes. -/
def master : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem master_eq : (List.range 542).filter (fun n => decide (n.Prime)) = master := by
  decide +kernel

theorem prime_eq {n p : ℕ} (hp : p.Prime) (hc : Nat.count Nat.Prime p = n - 1) :
    prime n = p := by
  simpa [prime, hc] using Nat.nth_count hp

theorem range_lt {p N : ℕ} (h : p ≤ N) :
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

theorem count_of {p i : ℕ} (hp : p ≤ 542)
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

/-- Witness `k` for `n = j + 4`, `j < 97`. -/
def ks : List ℕ := [1, 15, 9, 3, 1, 2, 8, 1, 7, 2, 1, 2, 3, 6, 1, 1, 5, 4, 1, 2, 6, 3, 2, 6, 12, 3, 3, 1, 2, 45, 1, 5, 3, 1, 15, 3, 3, 2, 3, 12, 9, 6, 6, 1, 42, 17, 1, 21, 6, 1, 6, 2, 2, 2, 1, 10, 2, 1, 2, 3, 5, 6, 5, 4, 1, 3, 1, 11, 12, 18, 1, 12, 2, 2, 1, 3, 1, 15, 1, 50, 48, 10, 3, 2, 1, 3, 1, 5, 5, 3, 2, 18, 5, 36, 12, 1, 39]

def chk (j : ℕ) : Bool :=
  primeB (master.getD (j + 3) 0) && decide (master.getD (j + 3) 0 ≤ 542) &&
    (master.filter (fun n => decide (n < master.getD (j + 3) 0))).length == j + 3 &&
    decide (1 ≤ ks.getD j 0) && good (prefixed (ks.getD j 0) (master.getD (j + 3) 0))

set_option maxRecDepth 100000 in
theorem chk_all : (List.range 97).all chk = true := by decide +kernel

end OMA.A114786H1

open OMA.A114786H1 in
theorem OMA.solution : OMA.R_oeis_a114786_R1.H1 := by
  intro n h1 h2
  have hc := List.all_eq_true.mp chk_all (n - 4) (List.mem_range.mpr (by omega))
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hp, hle⟩, hlen⟩, hk⟩, hg⟩ := hc
  have hn : n - 4 + 3 = n - 1 := by omega
  rw [hn] at hp hle hlen hg
  refine ⟨ks.getD (n - 4) 0, hk, ?_⟩
  rw [prime_eq (OMA.Pratt.primeB_spec hp) (count_of hle hlen)]
  exact good_spec hg
