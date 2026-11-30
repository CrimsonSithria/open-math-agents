import OMAReductions.R_oeis_a113576_R1
import Mathlib

/-! Step H1 of reduction oeis-a113576.R1: for 1 <= n <= 100 there is a (2n-1)-digit palindromic prime p with
2n-1 | p-1.  For each n an explicit witness p is given (for n >= 7: 10^(2n-2) + 1 + B*10^k with a centered
palindromic block B).  Primality: trial division for p < 10^4, otherwise a Pratt (Lucas) certificate
whose prime factors >= 10^4 are themselves certified, checked by the kernel with fast binary exponentiation.
The digit conditions are checked with a fuel-based digit list proven equal to `Nat.digits 10`. -/

namespace OMA.A113576H1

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
    fs.all (fun x => 0 < x.2 && ((decide (x.1 < 10000) && primeB x.1) || known.contains x.1) && powMod a ((p - 1) / x.1) p != 1)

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
    rcases (hall x hx).1.2 with ⟨_, h1⟩ | h1
    · exact primeB_spec h1
    · exact hk _ h1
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


def digs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, n => if n = 0 then [] else n % 10 :: digs f (n / 10)

theorem digs_eq : ∀ f n, n < 10 ^ f → digs f n = Nat.digits 10 n
  | 0, n, h => by simp at h; subst h; simp [digs]
  | f + 1, n, h => by
    unfold digs
    by_cases h0 : n = 0
    · subst h0; simp
    · rw [if_neg h0, Nat.digits_def' (by norm_num) (Nat.pos_of_ne_zero h0),
        digs_eq f (n / 10) (by rw [pow_succ] at h; omega)]

def chk (n p : ℕ) : Bool :=
  decide (p < 10 ^ 200) && (digs 200 p).length == 2 * n - 1 && (digs 200 p).reverse == digs 200 p &&
    (p - 1) % (2 * n - 1) == 0

theorem chk_spec {n p : ℕ} (h : chk n p = true) : (Nat.digits 10 p).length = 2 * n - 1 ∧
    (Nat.digits 10 p).reverse = Nat.digits 10 p ∧ 2 * n - 1 ∣ p - 1 := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  rw [digs_eq 200 p h0] at h1 h2
  exact ⟨h1, h2, Nat.dvd_of_mod_eq_zero h3⟩

theorem w1 : OMA.S_oeis_a113576.IsOddPalindromicPrime 1 2 :=
  ⟨primeB_spec (by decide +kernel), chk_spec (by decide +kernel)⟩

theorem w2 : OMA.S_oeis_a113576.IsOddPalindromicPrime 2 151 :=
  ⟨primeB_spec (by decide +kernel), chk_spec (by decide +kernel)⟩

def c3 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (10301, 2, [(2, 2), (5, 2), (103, 1)])]

set_option maxRecDepth 100000 in
theorem c3_ok : certOk [] c3 = true := by decide +kernel

theorem w3 : OMA.S_oeis_a113576.IsOddPalindromicPrime 3 10301 :=
  ⟨certPrime c3_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c4 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (1008001, 13, [(2, 7), (3, 2), (5, 3), (7, 1)])]

set_option maxRecDepth 100000 in
theorem c4_ok : certOk [] c4 = true := by decide +kernel

theorem w4 : OMA.S_oeis_a113576.IsOddPalindromicPrime 4 1008001 :=
  ⟨certPrime c4_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c5 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (100161001, 7, [(2, 3), (3, 2), (5, 3), (31, 1), (359, 1)])]

set_option maxRecDepth 100000 in
theorem c5_ok : certOk [] c5 = true := by decide +kernel

theorem w5 : OMA.S_oeis_a113576.IsOddPalindromicPrime 5 100161001 :=
  ⟨certPrime c5_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c6 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (10002520001, 3, [(2, 6), (5, 4), (11, 1), (127, 1), (179, 1)])]

set_option maxRecDepth 100000 in
theorem c6_ok : certOk [] c6 = true := by decide +kernel

theorem w6 : OMA.S_oeis_a113576.IsOddPalindromicPrime 6 10002520001 :=
  ⟨certPrime c6_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c7 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (1083972793801, 11, [(2, 3), (3, 1), (5, 2), (13, 2), (29, 1), (61, 1), (6043, 1)])]

set_option maxRecDepth 100000 in
theorem c7_ok : certOk [] c7 = true := by decide +kernel

theorem w7 : OMA.S_oeis_a113576.IsOddPalindromicPrime 7 1083972793801 :=
  ⟨certPrime c7_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c8 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (100397141793001, 34, [(2, 3), (3, 3), (5, 3), (13, 1), (43, 1), (761, 1), (8741, 1)])]

set_option maxRecDepth 100000 in
theorem c8_ok : certOk [] c8 = true := by decide +kernel

theorem w8 : OMA.S_oeis_a113576.IsOddPalindromicPrime 8 100397141793001 :=
  ⟨certPrime c8_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c9 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (16814491, 2, [(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (29, 1), (251, 1)]),
  (10007480608470001, 14, [(2, 4), (3, 2), (5, 4), (17, 1), (389, 1), (16814491, 1)])]

set_option maxRecDepth 100000 in
theorem c9_ok : certOk [] c9 = true := by decide +kernel

theorem w9 : OMA.S_oeis_a113576.IsOddPalindromicPrime 9 10007480608470001 :=
  ⟨certPrime c9_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c10 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (138241, 7, [(2, 10), (3, 3), (5, 1)]),
  (1000022150512200001, 17, [(2, 6), (3, 1), (5, 5), (19, 1), (241, 1), (2633, 1), (138241, 1)])]

set_option maxRecDepth 100000 in
theorem c10_ok : certOk [] c10 = true := by decide +kernel

theorem w10 : OMA.S_oeis_a113576.IsOddPalindromicPrime 10 1000022150512200001 :=
  ⟨certPrime c10_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c11 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (11783, 5, [(2, 1), (43, 1), (137, 1)]),
  (151703, 5, [(2, 1), (101, 1), (751, 1)]),
  (910219, 2, [(2, 1), (3, 1), (151703, 1)]),
  (10922629, 6, [(2, 2), (3, 1), (910219, 1)]),
  (100000939242939000001, 13, [(2, 6), (3, 1), (5, 6), (7, 1), (37, 1), (11783, 1), (10922629, 1)])]

set_option maxRecDepth 100000 in
theorem c11_ok : certOk [] c11 = true := by decide +kernel

theorem w11 : OMA.S_oeis_a113576.IsOddPalindromicPrime 11 100000939242939000001 :=
  ⟨certPrime c11_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c12 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (10000008788488780000001, 3, [(2, 8), (5, 7), (23, 2), (239, 1), (401, 1), (2089, 1), (4721, 1)])]

set_option maxRecDepth 100000 in
theorem c12_ok : certOk [] c12 = true := by decide +kernel

theorem w12 : OMA.S_oeis_a113576.IsOddPalindromicPrime 12 10000008788488780000001 :=
  ⟨certPrime c12_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c13 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (15377, 3, [(2, 4), (31, 2)]),
  (251186527, 3, [(2, 1), (3, 2), (17, 1), (701, 1), (1171, 1)]),
  (1000000013928293100000001, 7, [(2, 8), (3, 1), (5, 8), (863, 1), (15377, 1), (251186527, 1)])]

set_option maxRecDepth 100000 in
theorem c13_ok : certOk [] c13 = true := by decide +kernel

theorem w13 : OMA.S_oeis_a113576.IsOddPalindromicPrime 13 1000000013928293100000001 :=
  ⟨certPrime c13_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c14 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (4972739, 2, [(2, 1), (17, 1), (23, 1), (6359, 1)]),
  (2874243143, 5, [(2, 1), (17, 2), (4972739, 1)]),
  (56116723123933, 2, [(2, 2), (3, 1), (1627, 1), (2874243143, 1)]),
  (100000000606848606000000001, 7, [(2, 10), (3, 4), (5, 9), (11, 1), (56116723123933, 1)])]

set_option maxRecDepth 100000 in
theorem c14_ok : certOk [] c14 = true := by decide +kernel

theorem w14 : OMA.S_oeis_a113576.IsOddPalindromicPrime 14 100000000606848606000000001 :=
  ⟨certPrime c14_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c15 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (37693, 2, [(2, 2), (3, 3), (349, 1)]),
  (904633, 5, [(2, 3), (3, 1), (37693, 1)]),
  (936283, 2, [(2, 1), (3, 1), (19, 1), (43, 1), (191, 1)]),
  (23715789975893, 2, [(2, 2), (7, 1), (904633, 1), (936283, 1)]),
  (47431579951787, 2, [(2, 1), (23715789975893, 1)]),
  (10000000001235253210000000001, 3, [(2, 10), (5, 10), (29, 1), (727, 1), (47431579951787, 1)])]

set_option maxRecDepth 100000 in
theorem c15_ok : certOk [] c15 = true := by decide +kernel

theorem w15 : OMA.S_oeis_a113576.IsOddPalindromicPrime 15 10000000001235253210000000001 :=
  ⟨certPrime c15_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c16 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (29201, 3, [(2, 4), (5, 2), (73, 1)]),
  (58403, 2, [(2, 1), (29201, 1)]),
  (21372694657, 11, [(2, 7), (3, 1), (953, 1), (58403, 1)]),
  (1496088625991, 7, [(2, 1), (5, 1), (7, 1), (21372694657, 1)]),
  (1000000000063193913600000000001, 7, [(2, 17), (3, 1), (5, 11), (31, 1), (1123, 1), (1496088625991, 1)])]

set_option maxRecDepth 100000 in
theorem c16_ok : certOk [] c16 = true := by decide +kernel

theorem w16 : OMA.S_oeis_a113576.IsOddPalindromicPrime 16 1000000000063193913600000000001 :=
  ⟨certPrime c16_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c17 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (178489, 14, [(2, 3), (3, 2), (37, 1), (67, 1)]),
  (1784891, 2, [(2, 1), (5, 1), (178489, 1)]),
  (474241, 7, [(2, 7), (3, 1), (5, 1), (13, 1), (19, 1)]),
  (9537934993, 5, [(2, 4), (3, 1), (419, 1), (474241, 1)]),
  (100000000000268141862000000000001, 7, [(2, 13), (3, 1), (5, 12), (11, 1), (89, 1), (1784891, 1), (9537934993, 1)])]

set_option maxRecDepth 100000 in
theorem c17_ok : certOk [] c17 = true := by decide +kernel

theorem w17 : OMA.S_oeis_a113576.IsOddPalindromicPrime 17 100000000000268141862000000000001 :=
  ⟨certPrime c17_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c18 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (131171, 6, [(2, 1), (5, 1), (13, 1), (1009, 1)]),
  (8132603, 2, [(2, 1), (31, 1), (131171, 1)]),
  (48795619, 2, [(2, 1), (3, 1), (8132603, 1)]),
  (198633781, 6, [(2, 2), (3, 2), (5, 1), (17, 1), (139, 1), (467, 1)]),
  (10000000000007497579470000000000001, 19, [(2, 13), (3, 1), (5, 13), (7, 1), (17, 3), (48795619, 1), (198633781, 1)])]

set_option maxRecDepth 100000 in
theorem c18_ok : certOk [] c18 = true := by decide +kernel

theorem w18 : OMA.S_oeis_a113576.IsOddPalindromicPrime 18 10000000000007497579470000000000001 :=
  ⟨certPrime c18_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c19 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (59581, 6, [(2, 2), (3, 2), (5, 1), (331, 1)]),
  (9327697, 5, [(2, 4), (3, 1), (7, 1), (17, 1), (23, 1), (71, 1)]),
  (908144579921, 3, [(2, 4), (5, 1), (1217, 1), (9327697, 1)]),
  (1000000000000051316131500000000000001, 41, [(2, 14), (3, 3), (5, 15), (37, 2), (59581, 1), (908144579921, 1)])]

set_option maxRecDepth 100000 in
theorem c19_ok : certOk [] c19 = true := by decide +kernel

theorem w19 : OMA.S_oeis_a113576.IsOddPalindromicPrime 19 1000000000000051316131500000000000001 :=
  ⟨certPrime c19_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c20 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (653963, 2, [(2, 1), (79, 1), (4139, 1)]),
  (1307927, 5, [(2, 1), (653963, 1)]),
  (23556307, 2, [(2, 1), (3, 1), (47, 1), (103, 1), (811, 1)]),
  (18515257303, 3, [(2, 1), (3, 1), (131, 1), (23556307, 1)]),
  (100000000000000836919638000000000000001, 11, [(2, 16), (3, 2), (5, 15), (7, 1), (13, 1), (2521, 1), (1307927, 1), (18515257303, 1)])]

set_option maxRecDepth 100000 in
theorem c20_ok : certOk [] c20 = true := by decide +kernel

theorem w20 : OMA.S_oeis_a113576.IsOddPalindromicPrime 20 100000000000000836919638000000000000001 :=
  ⟨certPrime c20_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c21 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (2086159, 3, [(2, 1), (3, 1), (271, 1), (1283, 1)]),
  (30983, 5, [(2, 1), (7, 1), (2213, 1)]),
  (1875524923, 2, [(2, 1), (3, 3), (19, 1), (59, 1), (30983, 1)]),
  (412615483061, 2, [(2, 2), (5, 1), (11, 1), (1875524923, 1)]),
  (10000000000000005672727650000000000000001, 7, [(2, 16), (3, 1), (5, 17), (41, 1), (1889, 1), (2086159, 1), (412615483061, 1)])]

set_option maxRecDepth 100000 in
theorem c21_ok : certOk [] c21 = true := by decide +kernel

theorem w21 : OMA.S_oeis_a113576.IsOddPalindromicPrime 21 10000000000000005672727650000000000000001 :=
  ⟨certPrime c21_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c22 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (35509, 2, [(2, 2), (3, 1), (11, 1), (269, 1)]),
  (14487673, 5, [(2, 3), (3, 1), (17, 1), (35509, 1)]),
  (57950693, 2, [(2, 2), (14487673, 1)]),
  (191999, 11, [(2, 1), (17, 1), (5647, 1)]),
  (236542769, 3, [(2, 4), (7, 1), (11, 1), (191999, 1)]),
  (473085539, 2, [(2, 1), (236542769, 1)]),
  (1000000000000000036411146300000000000000001, 7, [(2, 17), (3, 1), (5, 17), (11, 1), (19, 1), (43, 1), (83, 1), (163, 1), (57950693, 1), (473085539, 1)])]

set_option maxRecDepth 100000 in
theorem c22_ok : certOk [] c22 = true := by decide +kernel

theorem w22 : OMA.S_oeis_a113576.IsOddPalindromicPrime 22 1000000000000000036411146300000000000000001 :=
  ⟨certPrime c22_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c23 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (8912209, 13, [(2, 4), (3, 1), (83, 1), (2237, 1)]),
  (481259287, 5, [(2, 1), (3, 3), (8912209, 1)]),
  (100511874409, 19, [(2, 3), (3, 1), (11, 2), (23, 1), (733, 1), (2053, 1)]),
  (5555555555555555601087551, 11, [(2, 1), (5, 2), (2297, 1), (481259287, 1), (100511874409, 1)]),
  (100000000000000000819575918000000000000000001, 21, [(2, 19), (3, 2), (5, 18), (5555555555555555601087551, 1)])]

set_option maxRecDepth 100000 in
theorem c23_ok : certOk [] c23 = true := by decide +kernel

theorem w23 : OMA.S_oeis_a113576.IsOddPalindromicPrime 23 100000000000000000819575918000000000000000001 :=
  ⟨certPrime c23_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c24 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (32173, 5, [(2, 2), (3, 1), (7, 1), (383, 1)]),
  (965191, 6, [(2, 1), (3, 1), (5, 1), (32173, 1)]),
  (57911461, 2, [(2, 2), (3, 1), (5, 1), (965191, 1)]),
  (427151, 29, [(2, 1), (5, 2), (8543, 1)]),
  (854303, 5, [(2, 1), (427151, 1)]),
  (685445344138409, 3, [(2, 3), (7, 1), (3581, 1), (4001, 1), (854303, 1)]),
  (1370890688276819, 2, [(2, 1), (685445344138409, 1)]),
  (10000000000000000004613531640000000000000000001, 3, [(2, 21), (5, 19), (47, 1), (67, 1), (57911461, 1), (1370890688276819, 1)])]

set_option maxRecDepth 100000 in
theorem c24_ok : certOk [] c24 = true := by decide +kernel

theorem w24 : OMA.S_oeis_a113576.IsOddPalindromicPrime 24 10000000000000000004613531640000000000000000001 :=
  ⟨certPrime c24_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c25 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (7557713, 3, [(2, 4), (563, 1), (839, 1)]),
  (13331805733, 5, [(2, 2), (3, 2), (7, 2), (7557713, 1)]),
  (53327222933, 2, [(2, 2), (13331805733, 1)]),
  (746581121063, 10, [(2, 1), (7, 1), (53327222933, 1)]),
  (12673961111165489, 3, [(2, 4), (1061, 1), (746581121063, 1)]),
  (25347922222330979, 2, [(2, 1), (12673961111165489, 1)]),
  (6894634844474026289, 6, [(2, 4), (17, 1), (25347922222330979, 1)]),
  (82735618133688315469, 2, [(2, 2), (3, 1), (6894634844474026289, 1)]),
  (1000000000000000000023290923200000000000000000001, 17, [(2, 24), (3, 1), (5, 20), (7, 2), (13, 1), (59, 1), (67, 1), (82735618133688315469, 1)])]

set_option maxRecDepth 100000 in
theorem c25_ok : certOk [] c25 = true := by decide +kernel

theorem w25 : OMA.S_oeis_a113576.IsOddPalindromicPrime 25 1000000000000000000023290923200000000000000000001 :=
  ⟨certPrime c25_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c26 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (543061, 2, [(2, 2), (3, 2), (5, 1), (7, 1), (431, 1)]),
  (900083420987, 2, [(2, 1), (23, 1), (137, 1), (263, 1), (543061, 1)]),
  (1424292005369828801, 3, [(2, 6), (5, 2), (23, 1), (43, 1), (900083420987, 1)]),
  (12357157438588634677477, 2, [(2, 2), (3, 2), (241, 1), (1424292005369828801, 1)]),
  (100000000000000000000250363052000000000000000000001, 19, [(2, 23), (3, 2), (5, 21), (7, 1), (17, 1), (1889, 1), (12357157438588634677477, 1)])]

set_option maxRecDepth 100000 in
theorem c26_ok : certOk [] c26 = true := by decide +kernel

theorem w26 : OMA.S_oeis_a113576.IsOddPalindromicPrime 26 100000000000000000000250363052000000000000000000001 :=
  ⟨certPrime c26_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c27 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (11119, 3, [(2, 1), (3, 1), (17, 1), (109, 1)]),
  (26647, 3, [(2, 1), (3, 1), (4441, 1)]),
  (27271, 6, [(2, 1), (3, 3), (5, 1), (101, 1)]),
  (1431007, 5, [(2, 1), (3, 1), (79, 1), (3019, 1)]),
  (13970947099127, 5, [(2, 1), (179, 1), (27271, 1), (1431007, 1)]),
  (7075669984035463913, 3, [(2, 3), (29, 1), (37, 1), (59, 1), (13970947099127, 1)]),
  (10000000000000000000003942824930000000000000000000001, 17, [(2, 22), (3, 2), (5, 22), (53, 1), (11119, 1), (26647, 1), (7075669984035463913, 1)])]

set_option maxRecDepth 100000 in
theorem c27_ok : certOk [] c27 = true := by decide +kernel

theorem w27 : OMA.S_oeis_a113576.IsOddPalindromicPrime 27 10000000000000000000003942824930000000000000000000001 :=
  ⟨certPrime c27_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c28 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (71261, 3, [(2, 2), (5, 1), (7, 1), (509, 1)]),
  (414679, 6, [(2, 1), (3, 1), (11, 1), (61, 1), (103, 1)]),
  (10513, 7, [(2, 4), (3, 2), (73, 1)]),
  (420521, 3, [(2, 3), (5, 1), (10513, 1)]),
  (11093, 2, [(2, 2), (47, 1), (59, 1)]),
  (83463733, 5, [(2, 2), (3, 2), (11, 1), (19, 1), (11093, 1)]),
  (1000000000000000000000044379734400000000000000000000001, 3, [(2, 28), (5, 23), (7, 2), (11, 1), (13, 1), (43, 1), (71261, 1), (414679, 1), (420521, 1), (83463733, 1)])]

set_option maxRecDepth 100000 in
theorem c28_ok : certOk [] c28 = true := by decide +kernel

theorem w28 : OMA.S_oeis_a113576.IsOddPalindromicPrime 28 1000000000000000000000044379734400000000000000000000001 :=
  ⟨certPrime c28_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c29 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (192506287, 6, [(2, 1), (3, 1), (7, 1), (1423, 1), (3221, 1)]),
  (4041929, 6, [(2, 3), (11, 1), (23, 1), (1997, 1)]),
  (24001, 14, [(2, 6), (3, 1), (5, 3)]),
  (672029, 2, [(2, 2), (7, 1), (24001, 1)]),
  (21504929, 3, [(2, 5), (672029, 1)]),
  (43009859, 2, [(2, 1), (21504929, 1)]),
  (15188992805139577093, 7, [(2, 2), (3, 3), (809, 1), (4041929, 1), (43009859, 1)]),
  (9113395683083746255801, 7, [(2, 3), (3, 1), (5, 2), (15188992805139577093, 1)]),
  (100000000000000000000000955090559000000000000000000000001, 7, [(2, 24), (3, 1), (5, 24), (19, 1), (192506287, 1), (9113395683083746255801, 1)])]

set_option maxRecDepth 100000 in
theorem c29_ok : certOk [] c29 = true := by decide +kernel

theorem w29 : OMA.S_oeis_a113576.IsOddPalindromicPrime 29 100000000000000000000000955090559000000000000000000000001 :=
  ⟨certPrime c29_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c30 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (36269, 2, [(2, 2), (9067, 1)]),
  (11315929, 59, [(2, 3), (3, 1), (13, 1), (36269, 1)]),
  (995801753, 3, [(2, 3), (11, 1), (11315929, 1)]),
  (1310147, 2, [(2, 1), (349, 1), (1877, 1)]),
  (726251166217, 5, [(2, 3), (3, 2), (7699, 1), (1310147, 1)]),
  (339997388469153419, 2, [(2, 1), (79, 1), (2963, 1), (726251166217, 1)]),
  (10000000000000000000000003961316930000000000000000000000001, 31, [(2, 25), (3, 1), (5, 25), (11, 1), (37, 1), (41, 1), (59, 1), (995801753, 1), (339997388469153419, 1)])]

set_option maxRecDepth 100000 in
theorem c30_ok : certOk [] c30 = true := by decide +kernel

theorem w30 : OMA.S_oeis_a113576.IsOddPalindromicPrime 30 10000000000000000000000003961316930000000000000000000000001 :=
  ⟨certPrime c30_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c31 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (1953745613, 2, [(2, 2), (7, 1), (13, 1), (31, 1), (41, 2), (103, 1)]),
  (27352438583, 5, [(2, 1), (7, 1), (1953745613, 1)]),
  (26465591, 11, [(2, 1), (5, 1), (593, 1), (4463, 1)]),
  (451331, 2, [(2, 1), (5, 1), (11, 2), (373, 1)]),
  (2713401973, 5, [(2, 2), (3, 2), (167, 1), (451331, 1)]),
  (580668022223, 5, [(2, 1), (107, 1), (2713401973, 1)]),
  (153677223829328287931, 6, [(2, 1), (5, 1), (26465591, 1), (580668022223, 1)]),
  (1000000000000000000000000076977796700000000000000000000000001, 17, [(2, 26), (3, 1), (5, 26), (13, 1), (61, 1), (27352438583, 1), (153677223829328287931, 1)])]

set_option maxRecDepth 100000 in
theorem c31_ok : certOk [] c31 = true := by decide +kernel

theorem w31 : OMA.S_oeis_a113576.IsOddPalindromicPrime 31 1000000000000000000000000076977796700000000000000000000000001 :=
  ⟨certPrime c31_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c32 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (116461, 2, [(2, 2), (3, 2), (5, 1), (647, 1)]),
  (90417097, 5, [(2, 3), (3, 2), (7, 1), (11, 1), (47, 1), (347, 1)]),
  (361668389, 2, [(2, 2), (90417097, 1)]),
  (1244139258161, 6, [(2, 4), (5, 1), (43, 1), (361668389, 1)]),
  (118972234880399928541, 11, [(2, 2), (3, 1), (5, 1), (569, 1), (2801, 1), (1244139258161, 1)]),
  (646032392064138095884127635027, 2, [(2, 1), (3, 1), (19, 1), (409, 1), (116461, 1), (118972234880399928541, 1)]),
  (100000000000000000000000000753464357000000000000000000000000001, 41, [(2, 27), (3, 5), (5, 27), (7, 2), (13, 1), (646032392064138095884127635027, 1)])]

set_option maxRecDepth 100000 in
theorem c32_ok : certOk [] c32 = true := by decide +kernel

theorem w32 : OMA.S_oeis_a113576.IsOddPalindromicPrime 32 100000000000000000000000000753464357000000000000000000000000001 :=
  ⟨certPrime c32_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c33 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (15803, 2, [(2, 1), (7901, 1)]),
  (23830393, 5, [(2, 3), (3, 1), (23, 2), (1877, 1)]),
  (285964717, 2, [(2, 2), (3, 1), (23830393, 1)]),
  (147341, 3, [(2, 2), (5, 1), (53, 1), (139, 1)]),
  (1563993881, 3, [(2, 3), (5, 1), (17, 1), (887, 1), (2593, 1)]),
  (147481870349069441, 3, [(2, 7), (5, 1), (147341, 1), (1563993881, 1)]),
  (10000000000000000000000000008293939280000000000000000000000000001, 11, [(2, 31), (3, 2), (5, 28), (7, 1), (13, 1), (229, 1), (15803, 1), (285964717, 1), (147481870349069441, 1)])]

set_option maxRecDepth 100000 in
theorem c33_ok : certOk [] c33 = true := by decide +kernel

theorem w33 : OMA.S_oeis_a113576.IsOddPalindromicPrime 33 10000000000000000000000000008293939280000000000000000000000000001 :=
  ⟨certPrime c33_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c34 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (13327, 3, [(2, 1), (3, 1), (2221, 1)]),
  (170580109277, 2, [(2, 2), (379, 1), (8443, 1), (13327, 1)]),
  (95232237452619348865549, 2, [(2, 2), (3, 1), (29, 1), (373, 1), (677, 1), (6353, 1), (170580109277, 1)]),
  (1000000000000000000000000000051532351500000000000000000000000000001, 3, [(2, 29), (5, 30), (29, 1), (67, 1), (191, 1), (6581, 1), (8599, 1), (95232237452619348865549, 1)])]

set_option maxRecDepth 100000 in
theorem c34_ok : certOk [] c34 = true := by decide +kernel

theorem w34 : OMA.S_oeis_a113576.IsOddPalindromicPrime 34 1000000000000000000000000000051532351500000000000000000000000000001 :=
  ⟨certPrime c34_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c35 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (336857, 3, [(2, 3), (13, 1), (41, 1), (79, 1)]),
  (1642787, 2, [(2, 1), (397, 1), (2069, 1)]),
  (74761, 19, [(2, 3), (3, 1), (5, 1), (7, 1), (89, 1)]),
  (490581683, 5, [(2, 1), (17, 1), (193, 1), (74761, 1)]),
  (27427, 5, [(2, 1), (3, 1), (7, 1), (653, 1)]),
  (84420307, 2, [(2, 1), (3, 4), (19, 1), (27427, 1)]),
  (4196871142199, 7, [(2, 1), (7, 1), (53, 1), (67, 1), (84420307, 1)]),
  (100000000000000000000000000000405494504000000000000000000000000000001, 7, [(2, 33), (3, 2), (5, 30), (23, 1), (53, 1), (336857, 1), (1642787, 1), (490581683, 1), (4196871142199, 1)])]

set_option maxRecDepth 100000 in
theorem c35_ok : certOk [] c35 = true := by decide +kernel

theorem w35 : OMA.S_oeis_a113576.IsOddPalindromicPrime 35 100000000000000000000000000000405494504000000000000000000000000000001 :=
  ⟨certPrime c35_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c36 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (5289569, 3, [(2, 5), (47, 1), (3517, 1)]),
  (10579139, 2, [(2, 1), (5289569, 1)]),
  (68141, 3, [(2, 2), (5, 1), (3407, 1)]),
  (126613, 2, [(2, 2), (3, 2), (3517, 1)]),
  (35372633489, 3, [(2, 4), (19, 1), (919, 1), (126613, 1)]),
  (289239194228873881, 13, [(2, 3), (3, 1), (5, 1), (68141, 1), (35372633489, 1)]),
  (10000000000000000000000000000009556165590000000000000000000000000000001, 11, [(2, 31), (5, 31), (13, 1), (19, 2), (43, 1), (71, 1), (2909, 1), (7841, 1), (10579139, 1), (289239194228873881, 1)])]

set_option maxRecDepth 100000 in
theorem c36_ok : certOk [] c36 = true := by decide +kernel

theorem w36 : OMA.S_oeis_a113576.IsOddPalindromicPrime 36 10000000000000000000000000000009556165590000000000000000000000000000001 :=
  ⟨certPrime c36_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c37 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (12497, 3, [(2, 4), (11, 1), (71, 1)]),
  (10799, 19, [(2, 1), (5399, 1)]),
  (1749439, 6, [(2, 1), (3, 4), (10799, 1)]),
  (419999, 13, [(2, 1), (373, 1), (563, 1)]),
  (839999, 17, [(2, 1), (419999, 1)]),
  (10079989, 2, [(2, 2), (3, 1), (839999, 1)]),
  (17821420553, 3, [(2, 3), (13, 1), (17, 1), (10079989, 1)]),
  (463356934379, 2, [(2, 1), (13, 1), (17821420553, 1)]),
  (502624321, 7, [(2, 6), (3, 1), (5, 1), (11, 2), (4327, 1)]),
  (98704358909339, 6, [(2, 1), (7, 1), (13, 2), (83, 1), (502624321, 1)]),
  (1000000000000000000000000000000032027202300000000000000000000000000000001, 3, [(2, 32), (5, 32), (73, 1), (137, 1), (12497, 1), (1749439, 1), (463356934379, 1), (98704358909339, 1)])]

set_option maxRecDepth 100000 in
theorem c37_ok : certOk [] c37 = true := by decide +kernel

theorem w37 : OMA.S_oeis_a113576.IsOddPalindromicPrime 37 1000000000000000000000000000000032027202300000000000000000000000000000001 :=
  ⟨certPrime c37_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c38 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (10181, 2, [(2, 2), (5, 1), (509, 1)]),
  (873461, 2, [(2, 2), (5, 1), (7, 1), (17, 1), (367, 1)]),
  (9485173, 5, [(2, 2), (3, 2), (37, 1), (7121, 1)]),
  (4600181, 2, [(2, 2), (5, 1), (13, 2), (1361, 1)]),
  (303611947, 3, [(2, 1), (3, 1), (11, 1), (4600181, 1)]),
  (577712683137914515458789971, 2, [(2, 1), (5, 1), (7, 1), (17, 1), (193, 1), (873461, 1), (9485173, 1), (303611947, 1)]),
  (288312136221441342255832805347319, 7, [(2, 1), (7, 1), (43, 1), (829, 1), (577712683137914515458789971, 1)]),
  (100000000000000000000000000000000252848252000000000000000000000000000000001, 43, [(2, 35), (3, 1), (5, 33), (17, 1), (167, 1), (10181, 1), (288312136221441342255832805347319, 1)])]

set_option maxRecDepth 100000 in
theorem c38_ok : certOk [] c38 = true := by decide +kernel

theorem w38 : OMA.S_oeis_a113576.IsOddPalindromicPrime 38 100000000000000000000000000000000252848252000000000000000000000000000000001 :=
  ⟨certPrime c38_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c39 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (28087, 3, [(2, 1), (3, 1), (31, 1), (151, 1)]),
  (112349, 2, [(2, 2), (28087, 1)]),
  (13411, 2, [(2, 1), (3, 2), (5, 1), (149, 1)]),
  (43612573, 2, [(2, 2), (3, 1), (271, 1), (13411, 1)]),
  (959476607, 5, [(2, 1), (11, 1), (43612573, 1)]),
  (24946391783, 5, [(2, 1), (13, 1), (959476607, 1)]),
  (32803, 5, [(2, 1), (3, 1), (7, 1), (11, 1), (71, 1)]),
  (984091, 3, [(2, 1), (3, 1), (5, 1), (32803, 1)]),
  (192611, 18, [(2, 1), (5, 1), (11, 1), (17, 1), (103, 1)]),
  (615593616107, 2, [(2, 1), (7, 1), (167, 1), (1367, 1), (192611, 1)]),
  (4633747075961519683700891, 2, [(2, 1), (5, 1), (7, 1), (113, 1), (967, 1), (984091, 1), (615593616107, 1)]),
  (10000000000000000000000000000000009604140690000000000000000000000000000000001, 15, [(2, 34), (5, 34), (7, 1), (11, 1), (112349, 1), (24946391783, 1), (4633747075961519683700891, 1)])]

set_option maxRecDepth 100000 in
theorem c39_ok : certOk [] c39 = true := by decide +kernel

theorem w39 : OMA.S_oeis_a113576.IsOddPalindromicPrime 39 10000000000000000000000000000000009604140690000000000000000000000000000000001 :=
  ⟨certPrime c39_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c40 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (21143, 10, [(2, 1), (11, 1), (31, 2)]),
  (1589657599, 6, [(2, 1), (3, 2), (4177, 1), (21143, 1)]),
  (49393, 5, [(2, 4), (3, 2), (7, 3)]),
  (2155115377, 5, [(2, 4), (3, 3), (101, 1), (49393, 1)]),
  (14439628897, 5, [(2, 5), (3, 1), (7, 2), (11, 2), (23, 1), (1103, 1)]),
  (17385313191989, 2, [(2, 2), (7, 1), (43, 1), (14439628897, 1)]),
  (14176534716207039783609374091815744941, 2, [(2, 2), (3, 1), (5, 1), (3967, 1), (1589657599, 1), (2155115377, 1), (17385313191989, 1)]),
  (1000000000000000000000000000000000013967693100000000000000000000000000000000001, 3, [(2, 35), (5, 35), (79, 1), (8929, 1), (14176534716207039783609374091815744941, 1)])]

set_option maxRecDepth 100000 in
theorem c40_ok : certOk [] c40 = true := by decide +kernel

theorem w40 : OMA.S_oeis_a113576.IsOddPalindromicPrime 40 1000000000000000000000000000000000013967693100000000000000000000000000000000001 :=
  ⟨certPrime c40_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c41 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (11587, 2, [(2, 1), (3, 1), (1931, 1)]),
  (16253, 2, [(2, 2), (17, 1), (239, 1)]),
  (4318409, 11, [(2, 3), (17, 1), (113, 1), (281, 1)]),
  (104593, 5, [(2, 4), (3, 1), (2179, 1)]),
  (40163713, 5, [(2, 7), (3, 1), (104593, 1)]),
  (710476843, 2, [(2, 1), (3, 1), (19, 1), (787, 1), (7919, 1)]),
  (29601307186753, 5, [(2, 6), (3, 1), (7, 1), (31, 1), (710476843, 1)]),
  (43414368829348346237698062794057, 3, [(2, 3), (7, 1), (151, 1), (4318409, 1), (40163713, 1), (29601307186753, 1)]),
  (100000000000000000000000000000000000733747337000000000000000000000000000000000001, 17, [(2, 36), (3, 4), (5, 36), (151, 1), (11587, 1), (16253, 1), (43414368829348346237698062794057, 1)])]

set_option maxRecDepth 100000 in
theorem c41_ok : certOk [] c41 = true := by decide +kernel

theorem w41 : OMA.S_oeis_a113576.IsOddPalindromicPrime 41 100000000000000000000000000000000000733747337000000000000000000000000000000000001 :=
  ⟨certPrime c41_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c42 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (16649, 3, [(2, 3), (2081, 1)]),
  (116213077, 2, [(2, 2), (3, 3), (7, 1), (347, 1), (443, 1)]),
  (25171, 3, [(2, 1), (3, 1), (5, 1), (839, 1)]),
  (24566897, 3, [(2, 4), (61, 1), (25171, 1)]),
  (147401383, 5, [(2, 1), (3, 1), (24566897, 1)]),
  (808307, 2, [(2, 1), (47, 1), (8599, 1)]),
  (1592621239945277, 2, [(2, 2), (47, 1), (113, 1), (163, 1), (569, 1), (808307, 1)]),
  (182592640201932852652121580405034298287, 3, [(2, 1), (3, 1), (67, 1), (16649, 1), (116213077, 1), (147401383, 1), (1592621239945277, 1)]),
  (10000000000000000000000000000000000004680608640000000000000000000000000000000000001, 3, [(2, 43), (5, 37), (83, 1), (1031, 1), (182592640201932852652121580405034298287, 1)])]

set_option maxRecDepth 100000 in
theorem c42_ok : certOk [] c42 = true := by decide +kernel

theorem w42 : OMA.S_oeis_a113576.IsOddPalindromicPrime 42 10000000000000000000000000000000000004680608640000000000000000000000000000000000001 :=
  ⟨certPrime c42_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c43 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (404167, 3, [(2, 1), (3, 1), (7, 1), (9623, 1)]),
  (53569, 19, [(2, 6), (3, 3), (31, 1)]),
  (78147692929693, 2, [(2, 2), (3, 3), (2179, 1), (6199, 1), (53569, 1)]),
  (939611, 2, [(2, 1), (5, 1), (7, 1), (31, 1), (433, 1)]),
  (514512191381, 2, [(2, 2), (5, 1), (11, 1), (19, 1), (131, 1), (939611, 1)]),
  (1089736821344959, 3, [(2, 1), (3, 1), (353, 1), (514512191381, 1)]),
  (1255158870825123776201, 3, [(2, 3), (5, 2), (13, 1), (443, 1), (1089736821344959, 1)]),
  (1000000000000000000000000000000000000062031302600000000000000000000000000000000000001, 14, [(2, 39), (3, 1), (5, 38), (17, 1), (2473, 1), (404167, 1), (78147692929693, 1), (1255158870825123776201, 1)])]

set_option maxRecDepth 100000 in
theorem c43_ok : certOk [] c43 = true := by decide +kernel

theorem w43 : OMA.S_oeis_a113576.IsOddPalindromicPrime 43 1000000000000000000000000000000000000062031302600000000000000000000000000000000000001 :=
  ⟨certPrime c43_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c44 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (120277, 2, [(2, 2), (3, 2), (13, 1), (257, 1)]),
  (12739, 2, [(2, 1), (3, 1), (11, 1), (193, 1)]),
  (50957, 2, [(2, 2), (12739, 1)]),
  (713399, 11, [(2, 1), (7, 1), (50957, 1)]),
  (107309, 2, [(2, 2), (139, 1), (193, 1)]),
  (725838077, 2, [(2, 2), (19, 1), (89, 1), (107309, 1)]),
  (11897, 3, [(2, 3), (1487, 1)]),
  (14867, 2, [(2, 1), (7433, 1)]),
  (38189, 2, [(2, 2), (9547, 1)]),
  (73378559563, 2, [(2, 1), (3, 1), (7, 1), (11, 1), (4159, 1), (38189, 1)]),
  (51914655514560282149, 2, [(2, 2), (11897, 1), (14867, 1), (73378559563, 1)]),
  (100000000000000000000000000000000000000185151581000000000000000000000000000000000000001, 23, [(2, 39), (3, 2), (5, 39), (29, 1), (71, 1), (1669, 1), (120277, 1), (713399, 1), (725838077, 1), (51914655514560282149, 1)])]

set_option maxRecDepth 100000 in
theorem c44_ok : certOk [] c44 = true := by decide +kernel

theorem w44 : OMA.S_oeis_a113576.IsOddPalindromicPrime 44 100000000000000000000000000000000000000185151581000000000000000000000000000000000000001 :=
  ⟨certPrime c44_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c45 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (25747, 2, [(2, 1), (3, 1), (7, 1), (613, 1)]),
  (2265737, 3, [(2, 3), (11, 1), (25747, 1)]),
  (18125897, 3, [(2, 3), (2265737, 1)]),
  (11047, 3, [(2, 1), (3, 1), (7, 1), (263, 1)]),
  (44189, 2, [(2, 2), (11047, 1)]),
  (211746881, 3, [(2, 6), (5, 1), (149, 1), (4441, 1)]),
  (954402058299919, 3, [(2, 1), (3, 1), (17, 1), (44189, 1), (211746881, 1)]),
  (27823, 6, [(2, 1), (3, 1), (4637, 1)]),
  (945983, 5, [(2, 1), (17, 1), (27823, 1)]),
  (1509269, 2, [(2, 2), (127, 1), (2971, 1)]),
  (3018539, 2, [(2, 1), (1509269, 1)]),
  (4009039, 3, [(2, 1), (3, 1), (11, 1), (19, 1), (23, 1), (139, 1)]),
  (40593746529561945702079, 11, [(2, 1), (3, 2), (197, 1), (945983, 1), (3018539, 1), (4009039, 1)]),
  (10000000000000000000000000000000000000008212421280000000000000000000000000000000000000001, 3, [(2, 44), (5, 40), (89, 1), (18125897, 1), (954402058299919, 1), (40593746529561945702079, 1)])]

set_option maxRecDepth 100000 in
theorem c45_ok : certOk [] c45 = true := by decide +kernel

theorem w45 : OMA.S_oeis_a113576.IsOddPalindromicPrime 45 10000000000000000000000000000000000000008212421280000000000000000000000000000000000000001 :=
  ⟨certPrime c45_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c46 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (201101, 7, [(2, 2), (5, 2), (2011, 1)]),
  (54525720737, 3, [(2, 5), (37, 1), (229, 1), (201101, 1)]),
  (176747, 2, [(2, 1), (67, 1), (1319, 1)]),
  (18757, 2, [(2, 2), (3, 2), (521, 1)]),
  (14923744453, 6, [(2, 2), (3, 3), (53, 1), (139, 1), (18757, 1)]),
  (59694977813, 2, [(2, 2), (14923744453, 1)]),
  (3581698668781, 2, [(2, 2), (3, 1), (5, 1), (59694977813, 1)]),
  (3674643749235866951, 11, [(2, 1), (5, 2), (17, 2), (71, 1), (3581698668781, 1)]),
  (6494822587461917759883971, 6, [(2, 1), (5, 1), (176747, 1), (3674643749235866951, 1)]),
  (25732487091524118164660293103, 5, [(2, 1), (7, 1), (283, 1), (6494822587461917759883971, 1)]),
  (83974214680073597109116826138847463, 5, [(2, 1), (17, 1), (41, 1), (2341, 1), (25732487091524118164660293103, 1)]),
  (1000000000000000000000000000000000000000040546450400000000000000000000000000000000000000001, 11, [(2, 44), (3, 1), (5, 41), (7, 1), (13, 1), (54525720737, 1), (83974214680073597109116826138847463, 1)])]

set_option maxRecDepth 100000 in
theorem c46_ok : certOk [] c46 = true := by decide +kernel

theorem w46 : OMA.S_oeis_a113576.IsOddPalindromicPrime 46 1000000000000000000000000000000000000000040546450400000000000000000000000000000000000000001 :=
  ⟨certPrime c46_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c47 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (172589, 2, [(2, 2), (13, 1), (3319, 1)]),
  (3451781, 10, [(2, 2), (5, 1), (172589, 1)]),
  (11045699201, 3, [(2, 7), (5, 2), (3451781, 1)]),
  (27751, 3, [(2, 1), (3, 1), (5, 3), (37, 1)]),
  (14906188513091, 7, [(2, 1), (5, 1), (7, 1), (41, 1), (211, 1), (887, 1), (27751, 1)]),
  (13399, 3, [(2, 1), (3, 1), (7, 1), (11, 1), (29, 1)]),
  (53597, 2, [(2, 2), (13399, 1)]),
  (13000273933, 2, [(2, 2), (3, 1), (17, 1), (29, 1), (41, 1), (53597, 1)]),
  (18169, 11, [(2, 3), (3, 1), (757, 1)]),
  (208499, 2, [(2, 1), (61, 1), (1709, 1)]),
  (30305746649, 3, [(2, 3), (18169, 1), (208499, 1)]),
  (242445973193, 3, [(2, 3), (30305746649, 1)]),
  (44126096916464845492967, 5, [(2, 1), (7, 1), (13000273933, 1), (242445973193, 1)]),
  (100000000000000000000000000000000000000000803676308000000000000000000000000000000000000000001, 11, [(2, 44), (3, 1), (5, 42), (31, 1), (37, 1), (11045699201, 1), (14906188513091, 1), (44126096916464845492967, 1)])]

set_option maxRecDepth 100000 in
theorem c47_ok : certOk [] c47 = true := by decide +kernel

theorem w47 : OMA.S_oeis_a113576.IsOddPalindromicPrime 47 100000000000000000000000000000000000000000803676308000000000000000000000000000000000000000001 :=
  ⟨certPrime c47_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c48 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (33343, 3, [(2, 1), (3, 1), (5557, 1)]),
  (1333721, 6, [(2, 3), (5, 1), (33343, 1)]),
  (23417, 3, [(2, 3), (2927, 1)]),
  (1813890139967, 5, [(2, 1), (17, 1), (41, 1), (181, 1), (307, 1), (23417, 1)]),
  (398043619, 10, [(2, 1), (3, 1), (7, 1), (29, 2), (59, 1), (191, 1)]),
  (219665147668579, 7, [(2, 1), (3, 2), (23, 1), (31, 1), (43, 1), (398043619, 1)]),
  (15313, 5, [(2, 4), (3, 1), (11, 1), (29, 1)]),
  (61253, 2, [(2, 2), (15313, 1)]),
  (457333, 6, [(2, 2), (3, 1), (23, 1), (1657, 1)]),
  (362207737, 10, [(2, 3), (3, 2), (11, 1), (457333, 1)]),
  (1064942904694129, 7, [(2, 4), (3, 1), (61253, 1), (362207737, 1)]),
  (10000000000000000000000000000000000000000009733333790000000000000000000000000000000000000000001, 14, [(2, 43), (3, 1), (5, 43), (19, 1), (31, 1), (1333721, 1), (1813890139967, 1), (219665147668579, 1), (1064942904694129, 1)])]

set_option maxRecDepth 100000 in
theorem c48_ok : certOk [] c48 = true := by decide +kernel

theorem w48 : OMA.S_oeis_a113576.IsOddPalindromicPrime 48 10000000000000000000000000000000000000000009733333790000000000000000000000000000000000000000001 :=
  ⟨certPrime c48_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c49 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (18341, 3, [(2, 2), (5, 1), (7, 1), (131, 1)]),
  (36683, 2, [(2, 1), (18341, 1)]),
  (700645301, 2, [(2, 2), (5, 2), (191, 1), (36683, 1)]),
  (51059, 2, [(2, 1), (7, 2), (521, 1)]),
  (39009077, 2, [(2, 2), (191, 1), (51059, 1)]),
  (523793, 3, [(2, 4), (19, 1), (1723, 1)]),
  (4219991, 29, [(2, 1), (5, 1), (479, 1), (881, 1)]),
  (3407811532141, 6, [(2, 2), (3, 1), (5, 1), (43, 1), (313, 1), (4219991, 1)]),
  (1249441498439187636637237, 6, [(2, 2), (3, 1), (7, 1), (13, 1), (641, 1), (523793, 1), (3407811532141, 1)]),
  (12494414984391876366372371, 2, [(2, 1), (5, 1), (1249441498439187636637237, 1)]),
  (14018733612487685283069800263, 3, [(2, 1), (3, 1), (11, 1), (17, 1), (12494414984391876366372371, 1)]),
  (1093715717864040553518073269667974503, 5, [(2, 1), (39009077, 1), (14018733612487685283069800263, 1)]),
  (1000000000000000000000000000000000000000000021403041200000000000000000000000000000000000000000001, 23, [(2, 46), (3, 2), (5, 44), (37, 1), (97, 1), (101, 1), (700645301, 1), (1093715717864040553518073269667974503, 1)])]

set_option maxRecDepth 100000 in
theorem c49_ok : certOk [] c49 = true := by decide +kernel

theorem w49 : OMA.S_oeis_a113576.IsOddPalindromicPrime 49 1000000000000000000000000000000000000000000021403041200000000000000000000000000000000000000000001 :=
  ⟨certPrime c49_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c50 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (18301691, 6, [(2, 1), (5, 1), (11, 1), (17, 1), (9787, 1)]),
  (366033821, 2, [(2, 2), (5, 1), (18301691, 1)]),
  (12487, 3, [(2, 1), (3, 1), (2081, 1)]),
  (69431, 13, [(2, 1), (5, 1), (53, 1), (131, 1)]),
  (1049518997, 2, [(2, 2), (3779, 1), (69431, 1)]),
  (2313139869389, 2, [(2, 2), (19, 1), (29, 1), (1049518997, 1)]),
  (4626279738779, 2, [(2, 1), (2313139869389, 1)]),
  (11473173752171921, 3, [(2, 4), (5, 1), (31, 1), (4626279738779, 1)]),
  (1146124165146966220217, 3, [(2, 3), (12487, 1), (11473173752171921, 1)]),
  (150559838514524468206436050730514354051079, 3, [(2, 1), (3, 2), (13, 1), (17, 1), (19, 1), (2089, 1), (2273, 1), (366033821, 1), (1146124165146966220217, 1)]),
  (100000000000000000000000000000000000000000000668202866000000000000000000000000000000000000000000001, 29, [(2, 46), (3, 4), (5, 45), (7, 1), (11, 1), (19, 1), (67, 1), (151, 1), (277, 1), (150559838514524468206436050730514354051079, 1)])]

set_option maxRecDepth 100000 in
theorem c50_ok : certOk [] c50 = true := by decide +kernel

theorem w50 : OMA.S_oeis_a113576.IsOddPalindromicPrime 50 100000000000000000000000000000000000000000000668202866000000000000000000000000000000000000000000001 :=
  ⟨certPrime c50_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c51 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (19319, 11, [(2, 1), (13, 1), (743, 1)]),
  (10890713, 3, [(2, 3), (7, 1), (439, 1), (443, 1)]),
  (144453579801514579, 3, [(2, 1), (3, 2), (7, 1), (5449, 1), (19319, 1), (10890713, 1)]),
  (35075351525924960985307, 2, [(2, 1), (3, 1), (11, 1), (13, 1), (283, 1), (144453579801514579, 1)]),
  (2039263, 13, [(2, 1), (3, 1), (71, 1), (4787, 1)]),
  (10889664421, 7, [(2, 2), (3, 1), (5, 1), (89, 1), (2039263, 1)]),
  (11177, 3, [(2, 3), (11, 1), (127, 1)]),
  (7799176477, 2, [(2, 2), (3, 3), (7, 1), (13, 1), (71, 1), (11177, 1)]),
  (55218169457161, 11, [(2, 3), (3, 1), (5, 1), (59, 1), (7799176477, 1)]),
  (331309016742967, 3, [(2, 1), (3, 1), (55218169457161, 1)]),
  (144313760479295241675084281, 3, [(2, 3), (5, 1), (10889664421, 1), (331309016742967, 1)]),
  (10000000000000000000000000000000000000000000002541514520000000000000000000000000000000000000000000001, 7, [(2, 48), (3, 1), (5, 46), (101, 1), (163, 1), (35075351525924960985307, 1), (144313760479295241675084281, 1)])]

set_option maxRecDepth 100000 in
theorem c51_ok : certOk [] c51 = true := by decide +kernel

theorem w51 : OMA.S_oeis_a113576.IsOddPalindromicPrime 51 10000000000000000000000000000000000000000000002541514520000000000000000000000000000000000000000000001 :=
  ⟨certPrime c51_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c52 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (143651, 2, [(2, 1), (5, 2), (13, 2), (17, 1)]),
  (284591, 13, [(2, 1), (5, 1), (149, 1), (191, 1)]),
  (643009, 7, [(2, 6), (3, 1), (17, 1), (197, 1)]),
  (84877189, 2, [(2, 2), (3, 1), (11, 1), (643009, 1)]),
  (120583178200737409, 7, [(2, 7), (3, 1), (13, 1), (284591, 1), (84877189, 1)]),
  (10259, 2, [(2, 1), (23, 1), (223, 1)]),
  (97891379, 6, [(2, 1), (13, 1), (367, 1), (10259, 1)]),
  (1957827581, 2, [(2, 2), (5, 1), (97891379, 1)]),
  (622589170759, 3, [(2, 1), (3, 1), (53, 1), (1957827581, 1)]),
  (15988442614308138388681, 31, [(2, 3), (3, 2), (5, 1), (7, 1), (17, 1), (71, 1), (8443, 1), (622589170759, 1)]),
  (10798284800442297745426116515652653732481132697211, 2, [(2, 1), (5, 1), (7, 1), (557, 1), (143651, 1), (120583178200737409, 1), (15988442614308138388681, 1)]),
  (1000000000000000000000000000000000000000000000030428240300000000000000000000000000000000000000000000001, 7, [(2, 47), (3, 5), (5, 47), (37, 1), (103, 1), (10798284800442297745426116515652653732481132697211, 1)])]

set_option maxRecDepth 100000 in
theorem c52_ok : certOk [] c52 = true := by decide +kernel

theorem w52 : OMA.S_oeis_a113576.IsOddPalindromicPrime 52 1000000000000000000000000000000000000000000000030428240300000000000000000000000000000000000000000000001 :=
  ⟨certPrime c52_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c53 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (107761, 14, [(2, 4), (3, 1), (5, 1), (449, 1)]),
  (3695119948517, 2, [(2, 2), (83, 1), (179, 1), (577, 1), (107761, 1)]),
  (12757, 2, [(2, 2), (3, 1), (1063, 1)]),
  (40487, 5, [(2, 1), (31, 1), (653, 1)]),
  (4615519, 3, [(2, 1), (3, 1), (19, 1), (40487, 1)]),
  (36874099, 2, [(2, 1), (3, 2), (19, 1), (137, 1), (787, 1)]),
  (33018543208561, 23, [(2, 4), (3, 1), (5, 1), (7, 1), (13, 1), (41, 1), (36874099, 1)]),
  (4733050318145945618322549136527079, 3, [(2, 1), (3, 1), (29, 1), (1579, 1), (8861, 1), (12757, 1), (4615519, 1), (33018543208561, 1)]),
  (33046157321294992307128038071232065579, 2, [(2, 1), (3491, 1), (4733050318145945618322549136527079, 1)]),
  (100000000000000000000000000000000000000000000000193747391000000000000000000000000000000000000000000000001, 29, [(2, 48), (3, 3), (5, 48), (7, 2), (619, 1), (3695119948517, 1), (33046157321294992307128038071232065579, 1)])]

set_option maxRecDepth 100000 in
theorem c53_ok : certOk [] c53 = true := by decide +kernel

theorem w53 : OMA.S_oeis_a113576.IsOddPalindromicPrime 53 100000000000000000000000000000000000000000000000193747391000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c53_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c54 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (19993, 10, [(2, 3), (3, 1), (7, 2), (17, 1)]),
  (79973, 2, [(2, 2), (19993, 1)]),
  (1119623, 5, [(2, 1), (7, 1), (79973, 1)]),
  (65029, 2, [(2, 2), (3, 1), (5419, 1)]),
  (2210987, 2, [(2, 1), (17, 1), (65029, 1)]),
  (19200211109, 2, [(2, 2), (13, 1), (167, 1), (2210987, 1)]),
  (42641, 3, [(2, 4), (5, 1), (13, 1), (41, 1)]),
  (44263, 3, [(2, 1), (3, 2), (2459, 1)]),
  (101920603483, 2, [(2, 1), (3, 3), (42641, 1), (44263, 1)]),
  (84941853989973997, 2, [(2, 2), (3, 1), (199, 1), (349, 1), (101920603483, 1)]),
  (66317023, 3, [(2, 1), (3, 3), (769, 1), (1597, 1)]),
  (24029075814186132449, 3, [(2, 5), (11, 2), (277, 1), (293, 1), (1153, 1), (66317023, 1)]),
  (10000000000000000000000000000000000000000000000001637773610000000000000000000000000000000000000000000000001, 11, [(2, 49), (3, 1), (5, 49), (71, 1), (107, 1), (1119623, 1), (19200211109, 1), (84941853989973997, 1), (24029075814186132449, 1)])]

set_option maxRecDepth 100000 in
theorem c54_ok : certOk [] c54 = true := by decide +kernel

theorem w54 : OMA.S_oeis_a113576.IsOddPalindromicPrime 54 10000000000000000000000000000000000000000000000001637773610000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c54_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c55 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (594829, 2, [(2, 2), (3, 2), (13, 1), (31, 1), (41, 1)]),
  (2379317, 2, [(2, 2), (594829, 1)]),
  (551143, 3, [(2, 1), (3, 2), (67, 1), (457, 1)]),
  (367061239, 3, [(2, 1), (3, 2), (37, 1), (551143, 1)]),
  (3670612391, 31, [(2, 1), (5, 1), (367061239, 1)]),
  (139483270859, 2, [(2, 1), (19, 1), (3670612391, 1)]),
  (12239546959997211414641, 3, [(2, 4), (5, 1), (461, 1), (2379317, 1), (139483270859, 1)]),
  (95701, 2, [(2, 2), (3, 1), (5, 2), (11, 1), (29, 1)]),
  (57973, 5, [(2, 2), (3, 1), (4831, 1)]),
  (41392723, 2, [(2, 1), (3, 1), (7, 1), (17, 1), (57973, 1)]),
  (3279671773880597, 2, [(2, 2), (2099, 1), (9437, 1), (41392723, 1)]),
  (202857825253591529175327053, 3, [(2, 2), (11, 1), (37, 1), (397, 1), (95701, 1), (3279671773880597, 1)]),
  (926698174404596422945046798257807432119358724863344683, 2, [(2, 1), (59, 1), (3163, 1), (12239546959997211414641, 1), (202857825253591529175327053, 1)]),
  (1000000000000000000000000000000000000000000000000035247425300000000000000000000000000000000000000000000000001, 7, [(2, 50), (3, 2), (5, 50), (11, 1), (109, 1), (926698174404596422945046798257807432119358724863344683, 1)])]

set_option maxRecDepth 100000 in
theorem c55_ok : certOk [] c55 = true := by decide +kernel

theorem w55 : OMA.S_oeis_a113576.IsOddPalindromicPrime 55 1000000000000000000000000000000000000000000000000035247425300000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c55_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c56 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (9047873, 3, [(2, 6), (109, 1), (1297, 1)]),
  (242627762369, 3, [(2, 6), (419, 1), (9047873, 1)]),
  (78787, 2, [(2, 1), (3, 3), (1459, 1)]),
  (5796224549083, 13, [(2, 1), (3, 2), (11, 1), (569, 1), (653, 1), (78787, 1)]),
  (3308209, 13, [(2, 4), (3, 1), (41, 3)]),
  (144292504464919, 6, [(2, 1), (3, 3), (541, 1), (1493, 1), (3308209, 1)]),
  (67349, 2, [(2, 2), (113, 1), (149, 1)]),
  (2410559, 7, [(2, 1), (181, 1), (6659, 1)]),
  (2680541609, 3, [(2, 3), (139, 1), (2410559, 1)]),
  (8239984906067, 2, [(2, 1), (29, 1), (53, 1), (2680541609, 1)]),
  (2219818973754825533, 2, [(2, 2), (67349, 1), (8239984906067, 1)]),
  (100000000000000000000000000000000000000000000000000834515438000000000000000000000000000000000000000000000000001, 26, [(2, 52), (3, 1), (5, 51), (37, 1), (242627762369, 1), (5796224549083, 1), (144292504464919, 1), (2219818973754825533, 1)])]

set_option maxRecDepth 100000 in
theorem c56_ok : certOk [] c56 = true := by decide +kernel

theorem w56 : OMA.S_oeis_a113576.IsOddPalindromicPrime 56 100000000000000000000000000000000000000000000000000834515438000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c56_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c57 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (192581, 3, [(2, 2), (5, 1), (9629, 1)]),
  (36205229, 2, [(2, 2), (47, 1), (192581, 1)]),
  (22447241981, 2, [(2, 2), (5, 1), (31, 1), (36205229, 1)]),
  (10303, 3, [(2, 1), (3, 1), (17, 1), (101, 1)]),
  (2297653, 2, [(2, 2), (3, 1), (7, 1), (17, 1), (1609, 1)]),
  (1263709151, 11, [(2, 1), (5, 2), (11, 1), (2297653, 1)]),
  (6512671699940017, 5, [(2, 4), (3, 2), (13, 1), (2753, 1), (1263709151, 1)]),
  (14551, 3, [(2, 1), (3, 1), (5, 2), (97, 1)]),
  (43399, 13, [(2, 1), (3, 2), (2411, 1)]),
  (119984781311, 13, [(2, 1), (5, 1), (19, 1), (14551, 1), (43399, 1)]),
  (198766788719802601, 23, [(2, 3), (3, 1), (5, 2), (11, 1), (251, 1), (119984781311, 1)]),
  (1418122580671990583026544874687642614183667359, 14, [(2, 1), (7, 1), (13, 1), (53, 1), (73, 1), (151, 1), (10303, 1), (6512671699940017, 1), (198766788719802601, 1)]),
  (10000000000000000000000000000000000000000000000000006015951060000000000000000000000000000000000000000000000000001, 3, [(2, 53), (5, 52), (113, 1), (139, 1), (22447241981, 1), (1418122580671990583026544874687642614183667359, 1)])]

set_option maxRecDepth 100000 in
theorem c57_ok : certOk [] c57 = true := by decide +kernel

theorem w57 : OMA.S_oeis_a113576.IsOddPalindromicPrime 57 10000000000000000000000000000000000000000000000000006015951060000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c57_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c58 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (997046503, 3, [(2, 1), (3, 1), (131, 1), (587, 1), (2161, 1)]),
  (237982919, 11, [(2, 1), (79, 1), (1069, 1), (1409, 1)]),
  (1809146150239, 7, [(2, 1), (3, 1), (7, 1), (181, 1), (237982919, 1)]),
  (25997, 2, [(2, 2), (67, 1), (97, 1)]),
  (12899, 2, [(2, 1), (6449, 1)]),
  (25799, 7, [(2, 1), (12899, 1)]),
  (51599, 7, [(2, 1), (25799, 1)]),
  (206856883829, 2, [(2, 2), (7, 1), (19, 1), (479, 1), (719, 1), (1129, 1)]),
  (21099402150559, 3, [(2, 1), (3, 1), (17, 1), (206856883829, 1)]),
  (26520928136164661966761, 17, [(2, 3), (3, 1), (5, 1), (7, 1), (29, 1), (51599, 1), (21099402150559, 1)]),
  (7425859878126105350693081, 13, [(2, 3), (5, 1), (7, 1), (26520928136164661966761, 1)]),
  (4847101389850286611015813215814757, 2, [(2, 2), (6277, 1), (25997, 1), (7425859878126105350693081, 1)]),
  (40172776319079175432099059932672706017, 3, [(2, 5), (7, 1), (37, 1), (4847101389850286611015813215814757, 1)]),
  (145356847244149110636833047248171521249292322576127, 5, [(2, 1), (1809146150239, 1), (40172776319079175432099059932672706017, 1)]),
  (1000000000000000000000000000000000000000000000000000098773778900000000000000000000000000000000000000000000000000001, 7, [(2, 53), (3, 1), (5, 53), (23, 1), (997046503, 1), (145356847244149110636833047248171521249292322576127, 1)])]

set_option maxRecDepth 100000 in
theorem c58_ok : certOk [] c58 = true := by decide +kernel

theorem w58 : OMA.S_oeis_a113576.IsOddPalindromicPrime 58 1000000000000000000000000000000000000000000000000000098773778900000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c58_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c59 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (20749, 2, [(2, 2), (3, 1), (7, 1), (13, 1), (19, 1)]),
  (82997, 2, [(2, 2), (20749, 1)]),
  (4979347, 2, [(2, 1), (3, 1), (691, 1), (1201, 1)]),
  (19917389, 2, [(2, 2), (4979347, 1)]),
  (4421660359, 14, [(2, 1), (3, 1), (37, 1), (19917389, 1)]),
  (17686641437, 2, [(2, 2), (4421660359, 1)]),
  (10847, 5, [(2, 1), (11, 1), (17, 1), (29, 1)]),
  (1453499, 2, [(2, 1), (67, 1), (10847, 1)]),
  (69767953, 7, [(2, 4), (3, 1), (1453499, 1)]),
  (697679531, 2, [(2, 1), (5, 1), (69767953, 1)]),
  (43256130923, 2, [(2, 1), (31, 1), (697679531, 1)]),
  (18254087249507, 2, [(2, 1), (211, 1), (43256130923, 1)]),
  (5056201, 11, [(2, 3), (3, 2), (5, 2), (53, 2)]),
  (28403, 5, [(2, 1), (11, 1), (1291, 1)]),
  (43854233, 3, [(2, 3), (193, 1), (28403, 1)]),
  (78494479129086883, 2, [(2, 1), (3, 1), (59, 1), (5056201, 1), (43854233, 1)]),
  (408171291471251791601, 7, [(2, 4), (5, 2), (13, 1), (78494479129086883, 1)]),
  (5844196551285383152143119, 13, [(2, 1), (7159, 1), (408171291471251791601, 1)]),
  (100000000000000000000000000000000000000000000000000000293070392000000000000000000000000000000000000000000000000000001, 17, [(2, 57), (3, 2), (5, 54), (11, 1), (13, 1), (109, 1), (569, 1), (82997, 1), (17686641437, 1), (18254087249507, 1), (5844196551285383152143119, 1)])]

set_option maxRecDepth 100000 in
theorem c59_ok : certOk [] c59 = true := by decide +kernel

theorem w59 : OMA.S_oeis_a113576.IsOddPalindromicPrime 59 100000000000000000000000000000000000000000000000000000293070392000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c59_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c60 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (48661, 2, [(2, 2), (3, 1), (5, 1), (811, 1)]),
  (639181, 6, [(2, 2), (3, 2), (5, 1), (53, 1), (67, 1)]),
  (4830640223, 5, [(2, 1), (59, 1), (5237, 1), (7817, 1)]),
  (1081741, 7, [(2, 2), (3, 1), (5, 1), (11, 2), (149, 1)]),
  (23798303, 5, [(2, 1), (11, 1), (1081741, 1)]),
  (47596607, 5, [(2, 1), (23798303, 1)]),
  (551454288703, 3, [(2, 1), (3, 1), (1931, 1), (47596607, 1)]),
  (262822711, 6, [(2, 1), (3, 1), (5, 1), (41, 1), (157, 1), (1361, 1)]),
  (755509, 6, [(2, 2), (3, 1), (13, 1), (29, 1), (167, 1)]),
  (1350850093, 5, [(2, 2), (3, 1), (149, 1), (755509, 1)]),
  (32420402233, 5, [(2, 3), (3, 1), (1350850093, 1)]),
  (713248849127, 5, [(2, 1), (11, 1), (32420402233, 1)]),
  (111350049710241745238419, 3, [(2, 1), (3, 3), (11, 1), (262822711, 1), (713248849127, 1)]),
  (10000000000000000000000000000000000000000000000000000007654145670000000000000000000000000000000000000000000000000000001, 3, [(2, 55), (5, 55), (7, 1), (17, 2), (131, 1), (409, 1), (48661, 1), (639181, 1), (4830640223, 1), (551454288703, 1), (111350049710241745238419, 1)])]

set_option maxRecDepth 100000 in
theorem c60_ok : certOk [] c60 = true := by decide +kernel

theorem w60 : OMA.S_oeis_a113576.IsOddPalindromicPrime 60 10000000000000000000000000000000000000000000000000000007654145670000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c60_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c61 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (39391478219, 2, [(2, 1), (23, 2), (61, 1), (269, 1), (2269, 1)]),
  (4726977386281, 11, [(2, 3), (3, 1), (5, 1), (39391478219, 1)]),
  (4905726731, 6, [(2, 1), (5, 1), (379, 1), (509, 1), (2543, 1)]),
  (30465750185378903, 5, [(2, 1), (89, 1), (139, 1), (251, 1), (4905726731, 1)]),
  (426520502595304643, 2, [(2, 1), (7, 1), (30465750185378903, 1)]),
  (603953031674951374489, 7, [(2, 3), (3, 1), (59, 1), (426520502595304643, 1)]),
  (86719, 6, [(2, 1), (3, 1), (97, 1), (149, 1)]),
  (103307, 2, [(2, 1), (7, 1), (47, 1), (157, 1)]),
  (6821981053, 5, [(2, 2), (3, 1), (5503, 1), (103307, 1)]),
  (14764008599243647, 3, [(2, 1), (3, 1), (107, 1), (3371, 1), (6821981053, 1)]),
  (5121280246871239296773, 2, [(2, 2), (86719, 1), (14764008599243647, 1)]),
  (821405204987352020492941444644634756202462435297, 3, [(2, 5), (43, 1), (193, 1), (603953031674951374489, 1), (5121280246871239296773, 1)]),
  (41070260249367601024647072232231737810123121764851, 2, [(2, 1), (5, 2), (821405204987352020492941444644634756202462435297, 1)]),
  (1000000000000000000000000000000000000000000000000000707051716171507070000000000000000000000000000000000000000000000000001, 31, [(2, 52), (3, 2), (5, 52), (11, 3), (43, 1), (4726977386281, 1), (41070260249367601024647072232231737810123121764851, 1)])]

set_option maxRecDepth 100000 in
theorem c61_ok : certOk [] c61 = true := by decide +kernel

theorem w61 : OMA.S_oeis_a113576.IsOddPalindromicPrime 61 1000000000000000000000000000000000000000000000000000707051716171507070000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c61_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c62 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (49663, 3, [(2, 1), (3, 2), (31, 1), (89, 1)]),
  (57251, 2, [(2, 1), (5, 3), (229, 1)]),
  (97074460452647, 5, [(2, 1), (43, 1), (397, 1), (49663, 1), (57251, 1)]),
  (2661569, 3, [(2, 6), (7, 1), (13, 1), (457, 1)]),
  (3492001, 11, [(2, 5), (3, 2), (5, 3), (97, 1)]),
  (278826048287071, 6, [(2, 1), (3, 1), (5, 1), (2661569, 1), (3492001, 1)]),
  (112069, 6, [(2, 2), (3, 2), (11, 1), (283, 1)]),
  (72940331, 2, [(2, 1), (5, 1), (2293, 1), (3181, 1)]),
  (498766074882883766320381, 7, [(2, 2), (3, 1), (5, 1), (31, 1), (53, 1), (151, 1), (4099, 1), (112069, 1), (72940331, 1)]),
  (2599347643729031179185619193734691207841636469, 2, [(2, 2), (3, 1), (11, 1), (37, 1), (43, 1), (89, 1), (278826048287071, 1), (498766074882883766320381, 1)]),
  (100000000000000000000000000000000000000000000000000000000855161558000000000000000000000000000000000000000000000000000000001, 13, [(2, 58), (3, 3), (5, 57), (41, 1), (179, 1), (97074460452647, 1), (2599347643729031179185619193734691207841636469, 1)])]

set_option maxRecDepth 100000 in
theorem c62_ok : certOk [] c62 = true := by decide +kernel

theorem w62 : OMA.S_oeis_a113576.IsOddPalindromicPrime 62 100000000000000000000000000000000000000000000000000000000855161558000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c62_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c63 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (125201, 3, [(2, 4), (5, 2), (313, 1)]),
  (67858943, 5, [(2, 1), (271, 1), (125201, 1)]),
  (26339, 2, [(2, 1), (13, 1), (1013, 1)]),
  (266662989497, 3, [(2, 3), (19, 1), (43, 1), (1549, 1), (26339, 1)]),
  (15541, 6, [(2, 2), (3, 1), (5, 1), (7, 1), (37, 1)]),
  (11551, 7, [(2, 1), (3, 1), (5, 2), (7, 1), (11, 1)]),
  (114713, 3, [(2, 3), (13, 1), (1103, 1)]),
  (269117, 3, [(2, 2), (19, 1), (3541, 1)]),
  (11969, 3, [(2, 6), (11, 1), (17, 1)]),
  (76266469, 2, [(2, 2), (3, 3), (59, 1), (11969, 1)]),
  (108784491363911845445597, 2, [(2, 2), (11551, 1), (114713, 1), (269117, 1), (76266469, 1)]),
  (1410333340270982523615449566182378773, 2, [(2, 2), (43, 1), (67, 1), (191, 1), (379, 1), (15541, 1), (108784491363911845445597, 1)]),
  (51017398250962521809265272607081369734503, 3, [(2, 1), (3, 1), (6029, 1), (1410333340270982523615449566182378773, 1)]),
  (10000000000000000000000000000000000000000000000000000000004077977040000000000000000000000000000000000000000000000000000000001, 3, [(2, 61), (5, 58), (7, 1), (23, 1), (29, 2), (67858943, 1), (266662989497, 1), (51017398250962521809265272607081369734503, 1)])]

set_option maxRecDepth 100000 in
theorem c63_ok : certOk [] c63 = true := by decide +kernel

theorem w63 : OMA.S_oeis_a113576.IsOddPalindromicPrime 63 10000000000000000000000000000000000000000000000000000000004077977040000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c63_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c64 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (4667051, 2, [(2, 1), (5, 2), (31, 1), (3011, 1)]),
  (867287421433, 5, [(2, 3), (3, 2), (29, 1), (89, 1), (4667051, 1)]),
  (46833520757383, 3, [(2, 1), (3, 3), (867287421433, 1)]),
  (202637, 2, [(2, 2), (7, 1), (7237, 1)]),
  (22823881, 14, [(2, 3), (3, 1), (5, 1), (41, 1), (4639, 1)]),
  (4698962178584153, 3, [(2, 3), (127, 1), (202637, 1), (22823881, 1)]),
  (1506551, 7, [(2, 1), (5, 2), (29, 1), (1039, 1)]),
  (7285680637, 2, [(2, 2), (3, 1), (13, 1), (31, 1), (1506551, 1)]),
  (375103, 5, [(2, 1), (3, 2), (7, 1), (13, 1), (229, 1)]),
  (208099, 2, [(2, 1), (3, 2), (11, 1), (1051, 1)]),
  (81158611, 3, [(2, 1), (3, 1), (5, 1), (13, 1), (208099, 1)]),
  (486951667, 5, [(2, 1), (3, 1), (81158611, 1)]),
  (24841356235951337, 3, [(2, 3), (17, 1), (375103, 1), (486951667, 1)]),
  (4570625194911019305629852788927, 3, [(2, 1), (3, 2), (23, 1), (61, 1), (7285680637, 1), (24841356235951337, 1)]),
  (1000000000000000000000000000000000000000000000000000000000022213122200000000000000000000000000000000000000000000000000000000001, 13, [(2, 60), (3, 2), (5, 59), (127, 1), (4349, 1), (46833520757383, 1), (4698962178584153, 1), (4570625194911019305629852788927, 1)])]

set_option maxRecDepth 100000 in
theorem c64_ok : certOk [] c64 = true := by decide +kernel

theorem w64 : OMA.S_oeis_a113576.IsOddPalindromicPrime 64 1000000000000000000000000000000000000000000000000000000000022213122200000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c64_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c65 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (39371, 2, [(2, 1), (5, 1), (31, 1), (127, 1)]),
  (60722725381, 2, [(2, 2), (3, 1), (5, 1), (37, 1), (3049, 1), (8971, 1)]),
  (121441, 7, [(2, 5), (3, 1), (5, 1), (11, 1), (23, 1)]),
  (728647, 5, [(2, 1), (3, 1), (121441, 1)]),
  (237181884971, 2, [(2, 1), (5, 1), (43, 1), (757, 1), (728647, 1)]),
  (105517, 2, [(2, 2), (3, 3), (977, 1)]),
  (440821, 6, [(2, 2), (3, 2), (5, 1), (31, 1), (79, 1)]),
  (33502397, 3, [(2, 2), (19, 1), (440821, 1)]),
  (13936997153, 3, [(2, 5), (13, 1), (33502397, 1)]),
  (195117960143, 5, [(2, 1), (7, 1), (13936997153, 1)]),
  (85523, 2, [(2, 1), (61, 1), (701, 1)]),
  (171047, 5, [(2, 1), (85523, 1)]),
  (521609194877, 2, [(2, 2), (7, 1), (11, 1), (9901, 1), (171047, 1)]),
  (5302679075119583, 11, [(2, 1), (13, 1), (17, 1), (23, 1), (521609194877, 1)]),
  (1832577055476896580463763960322245579, 6, [(2, 1), (7, 1), (11, 1), (109, 1), (105517, 1), (195117960143, 1), (5302679075119583, 1)]),
  (100000000000000000000000000000000000000000000000000000000000600242006000000000000000000000000000000000000000000000000000000000001, 14, [(2, 61), (3, 1), (5, 60), (43, 1), (373, 1), (39371, 1), (60722725381, 1), (237181884971, 1), (1832577055476896580463763960322245579, 1)])]

set_option maxRecDepth 100000 in
theorem c65_ok : certOk [] c65 = true := by decide +kernel

theorem w65 : OMA.S_oeis_a113576.IsOddPalindromicPrime 65 100000000000000000000000000000000000000000000000000000000000600242006000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c65_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c66 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (10133, 2, [(2, 2), (17, 1), (149, 1)]),
  (2610017609, 3, [(2, 3), (11, 1), (2927, 1), (10133, 1)]),
  (20880140873, 3, [(2, 3), (2610017609, 1)]),
  (870151, 3, [(2, 1), (3, 1), (5, 2), (5801, 1)]),
  (40898999, 7, [(2, 1), (7, 1), (461, 1), (6337, 1)]),
  (2601667124389, 2, [(2, 2), (3, 3), (19, 1), (31, 1), (40898999, 1)]),
  (38723, 2, [(2, 1), (19, 1), (1019, 1)]),
  (19056529, 11, [(2, 4), (3, 2), (59, 1), (2243, 1)]),
  (2381037875285566771, 2, [(2, 1), (3, 4), (5, 1), (7, 1), (13, 1), (43, 1), (79, 1), (499, 1), (19056529, 1)]),
  (23810378752855667711, 13, [(2, 1), (5, 1), (2381037875285566771, 1)]),
  (3688037185787320083092213, 2, [(2, 2), (38723, 1), (23810378752855667711, 1)]),
  (171987926122005884754922261043, 2, [(2, 1), (7, 1), (3331, 1), (3688037185787320083092213, 1)]),
  (32705711272493854778442979746442412904508778249269, 6, [(2, 2), (3, 1), (7, 1), (870151, 1), (2601667124389, 1), (171987926122005884754922261043, 1)]),
  (10000000000000000000000000000000000000000000000000000000000005612421650000000000000000000000000000000000000000000000000000000000001, 11, [(2, 61), (3, 1), (5, 62), (7, 1), (29, 1), (131, 1), (3671, 1), (20880140873, 1), (32705711272493854778442979746442412904508778249269, 1)])]

set_option maxRecDepth 100000 in
theorem c66_ok : certOk [] c66 = true := by decide +kernel

theorem w66 : OMA.S_oeis_a113576.IsOddPalindromicPrime 66 10000000000000000000000000000000000000000000000000000000000005612421650000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c66_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c67 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (10799, 19, [(2, 1), (5399, 1)]),
  (2590982473, 5, [(2, 3), (3, 1), (13, 1), (769, 1), (10799, 1)]),
  (5767526984899, 3, [(2, 1), (3, 1), (7, 1), (53, 1), (2590982473, 1)]),
  (9747120604479311, 7, [(2, 1), (5, 1), (13, 2), (5767526984899, 1)]),
  (10631, 11, [(2, 1), (5, 1), (1063, 1)]),
  (707585982715033, 5, [(2, 3), (3, 1), (659, 1), (1613, 1), (2609, 1), (10631, 1)]),
  (53776534686342509, 2, [(2, 2), (19, 1), (707585982715033, 1)]),
  (44753, 3, [(2, 4), (2797, 1)]),
  (268519, 6, [(2, 1), (3, 1), (44753, 1)]),
  (2374289, 3, [(2, 4), (7, 1), (17, 1), (29, 1), (43, 1)]),
  (20731, 2, [(2, 1), (3, 1), (5, 1), (691, 1)]),
  (2639642075137, 10, [(2, 13), (3, 2), (11, 1), (157, 1), (20731, 1)]),
  (225621833145658293349, 6, [(2, 2), (3, 2), (2374289, 1), (2639642075137, 1)]),
  (46164816749002532685096459823, 3, [(2, 1), (3, 1), (127, 1), (268519, 1), (225621833145658293349, 1)]),
  (1212709192335677904438515643948581130244967256851806936696580258933, 2, [(2, 2), (11, 1), (17, 1), (67, 1), (9747120604479311, 1), (53776534686342509, 1), (46164816749002532685096459823, 1)]),
  (1000000000000000000000000000000000000000000000000000000000000081516151800000000000000000000000000000000000000000000000000000000000001, 6, [(2, 63), (5, 62), (7, 1), (19, 1), (31, 1), (1212709192335677904438515643948581130244967256851806936696580258933, 1)])]

set_option maxRecDepth 100000 in
theorem c67_ok : certOk [] c67 = true := by decide +kernel

theorem w67 : OMA.S_oeis_a113576.IsOddPalindromicPrime 67 1000000000000000000000000000000000000000000000000000000000000081516151800000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c67_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c68 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (127863806129, 3, [(2, 4), (37, 1), (103, 1), (229, 1), (9157, 1)]),
  (14087, 5, [(2, 1), (7043, 1)]),
  (122838641, 3, [(2, 4), (5, 1), (109, 1), (14087, 1)]),
  (762336606047, 5, [(2, 1), (29, 1), (107, 1), (122838641, 1)]),
  (469050951123048195382647157, 2, [(2, 2), (3, 1), (401, 1), (127863806129, 1), (762336606047, 1)]),
  (15493, 5, [(2, 2), (3, 1), (1291, 1)]),
  (92959, 6, [(2, 1), (3, 1), (15493, 1)]),
  (463963, 2, [(2, 1), (3, 1), (53, 1), (1459, 1)]),
  (5545411, 7, [(2, 1), (3, 1), (5, 1), (13, 1), (59, 1), (241, 1)]),
  (199634797, 2, [(2, 2), (3, 2), (5545411, 1)]),
  (27631, 6, [(2, 1), (3, 2), (5, 1), (307, 1)]),
  (13691, 2, [(2, 1), (5, 1), (37, 2)]),
  (2135797, 6, [(2, 2), (3, 1), (13, 1), (13691, 1)]),
  (2006483034839, 23, [(2, 1), (17, 1), (27631, 1), (2135797, 1)]),
  (11238780669713433187622298151108499719, 6, [(2, 1), (3, 3), (7, 1), (1721, 1), (92959, 1), (463963, 1), (199634797, 1), (2006483034839, 1)]),
  (100000000000000000000000000000000000000000000000000000000000000264929462000000000000000000000000000000000000000000000000000000000000001, 7, [(2, 64), (3, 4), (5, 63), (19, 1), (6163, 1), (469050951123048195382647157, 1), (11238780669713433187622298151108499719, 1)])]

set_option maxRecDepth 100000 in
theorem c68_ok : certOk [] c68 = true := by decide +kernel

theorem w68 : OMA.S_oeis_a113576.IsOddPalindromicPrime 68 100000000000000000000000000000000000000000000000000000000000000264929462000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c68_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c69 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (12161, 3, [(2, 7), (5, 1), (19, 1)]),
  (53289503, 5, [(2, 1), (7, 1), (313, 1), (12161, 1)]),
  (27733, 2, [(2, 2), (3, 1), (2311, 1)]),
  (367527485226581, 2, [(2, 2), (5, 1), (7, 1), (59, 1), (401, 1), (4001, 1), (27733, 1)]),
  (145597544135479332398292463, 3, [(2, 1), (3, 2), (7, 1), (59, 1), (53289503, 1), (367527485226581, 1)]),
  (3056611, 10, [(2, 1), (3, 1), (5, 1), (139, 1), (733, 1)]),
  (158657, 3, [(2, 6), (37, 1), (67, 1)]),
  (34269913, 7, [(2, 3), (3, 3), (158657, 1)]),
  (286427, 2, [(2, 1), (7, 1), (41, 1), (499, 1)]),
  (1942497502849, 26, [(2, 7), (3, 2), (7, 1), (29, 2), (286427, 1)]),
  (180686875735238683290204843817, 5, [(2, 3), (3, 1), (37, 1), (3056611, 1), (34269913, 1), (1942497502849, 1)]),
  (86221970232098547279252849421034231, 7, [(2, 1), (5, 1), (7, 1), (17, 1), (401, 1), (180686875735238683290204843817, 1)]),
  (14284285857128572857000014284285857128572857000014284285857128574863, 5, [(2, 1), (139, 1), (4093, 1), (145597544135479332398292463, 1), (86221970232098547279252849421034231, 1)]),
  (10000000000000000000000000000000000000000000000000000000000000001404340410000000000000000000000000000000000000000000000000000000000000001, 6, [(2, 64), (5, 64), (7, 1), (73, 1), (137, 1), (14284285857128572857000014284285857128572857000014284285857128574863, 1)])]

set_option maxRecDepth 100000 in
theorem c69_ok : certOk [] c69 = true := by decide +kernel

theorem w69 : OMA.S_oeis_a113576.IsOddPalindromicPrime 69 10000000000000000000000000000000000000000000000000000000000000001404340410000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c69_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c70 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (22079, 7, [(2, 1), (7, 1), (19, 1), (83, 1)]),
  (44159, 11, [(2, 1), (22079, 1)]),
  (48497, 3, [(2, 4), (7, 1), (433, 1)]),
  (161729, 3, [(2, 6), (7, 1), (19, 2)]),
  (14723, 2, [(2, 1), (17, 1), (433, 1)]),
  (271667353147, 2, [(2, 1), (3, 1), (7, 1), (17, 1), (43, 1), (601, 1), (14723, 1)]),
  (30013, 2, [(2, 2), (3, 1), (41, 1), (61, 1)]),
  (16427, 2, [(2, 1), (43, 1), (191, 1)]),
  (98563, 2, [(2, 1), (3, 1), (16427, 1)]),
  (27597641, 3, [(2, 3), (5, 1), (7, 1), (98563, 1)]),
  (193819391843923, 5, [(2, 1), (3, 2), (13, 1), (30013, 1), (27597641, 1)]),
  (498923, 2, [(2, 1), (313, 1), (797, 1)]),
  (93794669, 2, [(2, 2), (11, 1), (947, 1), (2251, 1)]),
  (27607674777865821599, 7, [(2, 1), (97, 1), (3041, 1), (498923, 1), (93794669, 1)]),
  (4954935933231128893367751356491204103, 5, [(2, 1), (463, 1), (193819391843923, 1), (27607674777865821599, 1)]),
  (10028790328859804880176328745538197104473, 3, [(2, 3), (11, 1), (23, 1), (4954935933231128893367751356491204103, 1)]),
  (1000000000000000000000000000000000000000000000000000000000000000071296921700000000000000000000000000000000000000000000000000000000000000001, 7, [(2, 65), (3, 2), (5, 65), (43, 1), (139, 1), (197, 1), (44159, 1), (48497, 1), (161729, 1), (271667353147, 1), (10028790328859804880176328745538197104473, 1)])]

set_option maxRecDepth 100000 in
theorem c70_ok : certOk [] c70 = true := by decide +kernel

theorem w70 : OMA.S_oeis_a113576.IsOddPalindromicPrime 70 1000000000000000000000000000000000000000000000000000000000000000071296921700000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c70_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c71 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (66763, 3, [(2, 1), (3, 2), (3709, 1)]),
  (14020231, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (66763, 1)]),
  (2663843891, 2, [(2, 1), (5, 1), (19, 1), (14020231, 1)]),
  (8151218458889887, 3, [(2, 1), (3, 2), (139, 1), (1223, 1), (2663843891, 1)]),
  (277141427602256159, 13, [(2, 1), (17, 1), (8151218458889887, 1)]),
  (1105794296133002074411, 2, [(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (277141427602256159, 1)]),
  (10987, 2, [(2, 1), (3, 1), (1831, 1)]),
  (6973913, 3, [(2, 3), (11, 1), (19, 1), (43, 1), (97, 1)]),
  (41843479, 3, [(2, 1), (3, 1), (6973913, 1)]),
  (1138064913241201133, 2, [(2, 2), (11, 1), (127, 1), (443, 1), (10987, 1), (41843479, 1)]),
  (22761298264824022661, 2, [(2, 2), (5, 1), (1138064913241201133, 1)]),
  (481801, 13, [(2, 3), (3, 1), (5, 2), (11, 1), (73, 1)]),
  (104033, 3, [(2, 5), (3251, 1)]),
  (624199, 3, [(2, 1), (3, 1), (104033, 1)]),
  (1269620767, 5, [(2, 1), (3, 2), (113, 1), (624199, 1)]),
  (7038777532249, 23, [(2, 3), (3, 2), (7, 1), (11, 1), (1269620767, 1)]),
  (974697456947105650247989, 2, [(2, 2), (3, 1), (43, 1), (557, 1), (481801, 1), (7038777532249, 1)]),
  (3993368316396937806412373423284184257022171221, 2, [(2, 2), (3, 2), (5, 1), (22761298264824022661, 1), (974697456947105650247989, 1)]),
  (11452980331426417628790686977979040449139587061829, 10, [(2, 2), (3, 1), (239, 1), (3993368316396937806412373423284184257022171221, 1)]),
  (100000000000000000000000000000000000000000000000000000000000000000422949224000000000000000000000000000000000000000000000000000000000000000001, 11, [(2, 69), (3, 1), (5, 66), (7, 1), (47, 1), (1105794296133002074411, 1), (11452980331426417628790686977979040449139587061829, 1)])]

set_option maxRecDepth 100000 in
theorem c71_ok : certOk [] c71 = true := by decide +kernel

theorem w71 : OMA.S_oeis_a113576.IsOddPalindromicPrime 71 100000000000000000000000000000000000000000000000000000000000000000422949224000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c71_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c72 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (25601, 3, [(2, 10), (5, 2)]),
  (51203, 2, [(2, 1), (25601, 1)]),
  (2252933, 2, [(2, 2), (11, 1), (51203, 1)]),
  (32647, 3, [(2, 1), (3, 1), (5441, 1)]),
  (195883, 2, [(2, 1), (3, 1), (32647, 1)]),
  (36434239, 3, [(2, 1), (3, 1), (31, 1), (195883, 1)]),
  (16567, 3, [(2, 1), (3, 1), (11, 1), (251, 1)]),
  (429750287, 5, [(2, 1), (7, 2), (563, 1), (7789, 1)]),
  (56957384037833, 3, [(2, 3), (16567, 1), (429750287, 1)]),
  (2096693, 2, [(2, 2), (13, 1), (61, 1), (661, 1)]),
  (33090008927, 5, [(2, 1), (13, 1), (607, 1), (2096693, 1)]),
  (597186112268461349, 2, [(2, 2), (607, 1), (7433, 1), (33090008927, 1)]),
  (166027, 2, [(2, 1), (3, 1), (7, 1), (59, 1), (67, 1)]),
  (9491683, 2, [(2, 1), (3, 1), (277, 1), (5711, 1)]),
  (15870093977, 5, [(2, 3), (11, 1), (19, 1), (9491683, 1)]),
  (3269239359263, 5, [(2, 1), (103, 1), (15870093977, 1)]),
  (8375791238431807, 3, [(2, 1), (3, 1), (7, 1), (61, 1), (3269239359263, 1)]),
  (909457299730798923996007, 6, [(2, 1), (3, 1), (109, 1), (166027, 1), (8375791238431807, 1)]),
  (166193272344725028423287481190581156009033559, 7, [(2, 1), (3, 2), (17, 1), (597186112268461349, 1), (909457299730798923996007, 1)]),
  (10000000000000000000000000000000000000000000000000000000000000000003405250430000000000000000000000000000000000000000000000000000000000000000001, 14, [(2, 67), (3, 2), (5, 67), (11, 1), (13, 1), (2252933, 1), (36434239, 1), (56957384037833, 1), (166193272344725028423287481190581156009033559, 1)])]

set_option maxRecDepth 100000 in
theorem c72_ok : certOk [] c72 = true := by decide +kernel

theorem w72 : OMA.S_oeis_a113576.IsOddPalindromicPrime 72 10000000000000000000000000000000000000000000000000000000000000000003405250430000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c72_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c73 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (2212099, 10, [(2, 1), (3, 1), (7, 1), (31, 1), (1699, 1)]),
  (103893497, 3, [(2, 3), (7, 1), (463, 1), (4007, 1)]),
  (10459, 2, [(2, 1), (3, 2), (7, 1), (83, 1)]),
  (3698969, 6, [(2, 3), (7, 1), (13, 1), (5081, 1)]),
  (1383414407, 10, [(2, 1), (11, 1), (17, 1), (3698969, 1)]),
  (8300486443, 2, [(2, 1), (3, 1), (1383414407, 1)]),
  (1590456207343231, 7, [(2, 1), (3, 2), (5, 1), (2129, 1), (8300486443, 1)]),
  (575955748907401183276097, 3, [(2, 6), (541, 1), (10459, 1), (1590456207343231, 1)]),
  (42979, 3, [(2, 1), (3, 1), (13, 1), (19, 1), (29, 1)]),
  (89491, 2, [(2, 1), (3, 1), (5, 1), (19, 1), (157, 1)]),
  (4295569, 13, [(2, 4), (3, 1), (89491, 1)]),
  (239737, 5, [(2, 3), (3, 1), (7, 1), (1427, 1)]),
  (1240878713, 3, [(2, 3), (647, 1), (239737, 1)]),
  (1414601732821, 6, [(2, 2), (3, 1), (5, 1), (19, 1), (1240878713, 1)]),
  (4178603602884406733341937, 3, [(2, 4), (42979, 1), (4295569, 1), (1414601732821, 1)]),
  (500079040063563065128376465055146280165649888521916963667, 2, [(2, 1), (103893497, 1), (575955748907401183276097, 1), (4178603602884406733341937, 1)]),
  (1000000000000000000000000000000000000000000000000000000000000000000063118113600000000000000000000000000000000000000000000000000000000000000000001, 6, [(2, 72), (5, 68), (29, 1), (1811, 1), (2179, 1), (4937, 1), (2212099, 1), (500079040063563065128376465055146280165649888521916963667, 1)])]

set_option maxRecDepth 100000 in
theorem c73_ok : certOk [] c73 = true := by decide +kernel

theorem w73 : OMA.S_oeis_a113576.IsOddPalindromicPrime 73 1000000000000000000000000000000000000000000000000000000000000000000063118113600000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c73_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c74 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (258607, 3, [(2, 1), (3, 3), (4789, 1)]),
  (10267, 2, [(2, 1), (3, 1), (29, 1), (59, 1)]),
  (174580069, 7, [(2, 2), (3, 1), (13, 1), (109, 1), (10267, 1)]),
  (1745800691, 2, [(2, 1), (5, 1), (174580069, 1)]),
  (785610310951, 3, [(2, 1), (3, 2), (5, 2), (1745800691, 1)]),
  (26414681136161, 7, [(2, 5), (5, 1), (179, 1), (227, 1), (1249, 1), (3253, 1)]),
  (211317449089288001, 3, [(2, 6), (5, 3), (26414681136161, 1)]),
  (5494253676321488027, 2, [(2, 1), (13, 1), (211317449089288001, 1)]),
  (28619, 2, [(2, 1), (41, 1), (349, 1)]),
  (678217, 10, [(2, 3), (3, 1), (7, 1), (11, 1), (367, 1)]),
  (56877199, 6, [(2, 1), (3, 1), (7, 1), (577, 1), (2347, 1)]),
  (2957614349, 2, [(2, 2), (13, 1), (56877199, 1)]),
  (3729357273032405436271, 3, [(2, 1), (3, 1), (5, 1), (29, 1), (2137, 1), (678217, 1), (2957614349, 1)]),
  (8784345079989243697811373901697, 3, [(2, 7), (643, 1), (28619, 1), (3729357273032405436271, 1)]),
  (316236422879612773121209460461093, 6, [(2, 2), (3, 2), (8784345079989243697811373901697, 1)]),
  (100000000000000000000000000000000000000000000000000000000000000000000470535074000000000000000000000000000000000000000000000000000000000000000000001, 29, [(2, 70), (3, 2), (5, 69), (7, 2), (13, 1), (31, 1), (797, 1), (258607, 1), (785610310951, 1), (5494253676321488027, 1), (316236422879612773121209460461093, 1)])]

set_option maxRecDepth 100000 in
theorem c74_ok : certOk [] c74 = true := by decide +kernel

theorem w74 : OMA.S_oeis_a113576.IsOddPalindromicPrime 74 100000000000000000000000000000000000000000000000000000000000000000000470535074000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c74_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c75 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (2890103, 5, [(2, 1), (17, 1), (167, 1), (509, 1)]),
  (5780207, 5, [(2, 1), (2890103, 1)]),
  (45718021, 6, [(2, 2), (3, 5), (5, 1), (23, 1), (409, 1)]),
  (274308127, 5, [(2, 1), (3, 1), (45718021, 1)]),
  (62633, 3, [(2, 3), (7829, 1)]),
  (263045822869, 2, [(2, 2), (3, 3), (37, 1), (1051, 1), (62633, 1)]),
  (15319, 3, [(2, 1), (3, 2), (23, 1), (37, 1)]),
  (76099, 7, [(2, 1), (3, 1), (11, 1), (1153, 1)]),
  (31032241, 39, [(2, 4), (3, 1), (5, 1), (31, 1), (43, 1), (97, 1)]),
  (50989, 2, [(2, 2), (3, 1), (7, 1), (607, 1)]),
  (1244131601, 3, [(2, 4), (5, 2), (61, 1), (50989, 1)]),
  (1299953, 3, [(2, 4), (113, 1), (719, 1)]),
  (2599907, 2, [(2, 1), (1299953, 1)]),
  (296389399, 3, [(2, 1), (3, 1), (19, 1), (2599907, 1)]),
  (3556672789, 2, [(2, 2), (3, 1), (296389399, 1)]),
  (3688300810193249329, 11, [(2, 4), (3, 1), (13, 1), (19, 1), (47, 1), (1861, 1), (3556672789, 1)]),
  (332005406801543664445115152444854921606256619, 2, [(2, 1), (15319, 1), (76099, 1), (31032241, 1), (1244131601, 1), (3688300810193249329, 1)]),
  (10000000000000000000000000000000000000000000000000000000000000000000008225752280000000000000000000000000000000000000000000000000000000000000000000001, 23, [(2, 72), (3, 1), (5, 70), (7, 1), (149, 1), (577, 1), (5780207, 1), (274308127, 1), (263045822869, 1), (332005406801543664445115152444854921606256619, 1)])]

set_option maxRecDepth 100000 in
theorem c75_ok : certOk [] c75 = true := by decide +kernel

theorem w75 : OMA.S_oeis_a113576.IsOddPalindromicPrime 75 10000000000000000000000000000000000000000000000000000000000000000000008225752280000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c75_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c76 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (3745519, 6, [(2, 1), (3, 1), (7, 1), (257, 1), (347, 1)]),
  (209701, 2, [(2, 2), (3, 2), (5, 2), (233, 1)]),
  (2516413, 14, [(2, 2), (3, 1), (209701, 1)]),
  (85558043, 2, [(2, 1), (17, 1), (2516413, 1)]),
  (3593437807, 3, [(2, 1), (3, 1), (7, 1), (85558043, 1)]),
  (129363761053, 2, [(2, 2), (3, 2), (3593437807, 1)]),
  (4657095397909, 2, [(2, 2), (3, 2), (129363761053, 1)]),
  (102456098753999, 7, [(2, 1), (11, 1), (4657095397909, 1)]),
  (15881, 3, [(2, 3), (5, 1), (397, 1)]),
  (12899, 2, [(2, 1), (6449, 1)]),
  (25799, 7, [(2, 1), (12899, 1)]),
  (1638855677, 2, [(2, 2), (15881, 1), (25799, 1)]),
  (13658686287178093121, 3, [(2, 6), (5, 1), (37, 1), (181, 1), (3889, 1), (1638855677, 1)]),
  (16573, 2, [(2, 2), (3, 1), (1381, 1)]),
  (32191, 6, [(2, 1), (3, 1), (5, 1), (29, 1), (37, 1)]),
  (30903361, 7, [(2, 6), (3, 1), (5, 1), (32191, 1)]),
  (15091, 2, [(2, 1), (3, 1), (5, 1), (503, 1)]),
  (58963, 3, [(2, 1), (3, 1), (31, 1), (317, 1)]),
  (33962689, 7, [(2, 6), (3, 2), (58963, 1)]),
  (229356570453423103, 5, [(2, 1), (3, 3), (8287, 1), (15091, 1), (33962689, 1)]),
  (52644506774523362940084262804829159, 7, [(2, 1), (11, 1), (13, 1), (1567, 1), (16573, 1), (30903361, 1), (229356570453423103, 1)]),
  (34514630533268951177560004735531497621293065846309531473, 5, [(2, 4), (3, 1), (13658686287178093121, 1), (52644506774523362940084262804829159, 1)]),
  (1000000000000000000000000000000000000000000000000000000000000000000000051377731500000000000000000000000000000000000000000000000000000000000000000000001, 3, [(2, 71), (5, 72), (151, 1), (3745519, 1), (102456098753999, 1), (34514630533268951177560004735531497621293065846309531473, 1)])]

set_option maxRecDepth 100000 in
theorem c76_ok : certOk [] c76 = true := by decide +kernel

theorem w76 : OMA.S_oeis_a113576.IsOddPalindromicPrime 76 1000000000000000000000000000000000000000000000000000000000000000000000051377731500000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c76_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c77 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (42689, 3, [(2, 6), (23, 1), (29, 1)]),
  (42149389, 6, [(2, 2), (3, 1), (503, 1), (6983, 1)]),
  (1964498722513, 5, [(2, 4), (3, 1), (971, 1), (42149389, 1)]),
  (1239773, 2, [(2, 2), (281, 1), (1103, 1)]),
  (14431, 3, [(2, 1), (3, 1), (5, 1), (13, 1), (37, 1)]),
  (463093, 2, [(2, 2), (3, 1), (7, 1), (37, 1), (149, 1)]),
  (1852373, 2, [(2, 2), (463093, 1)]),
  (935391963946897, 5, [(2, 4), (3, 7), (14431, 1), (1852373, 1)]),
  (34790211039550090031431, 12, [(2, 1), (3, 1), (5, 1), (1239773, 1), (935391963946897, 1)]),
  (7501891, 2, [(2, 1), (3, 1), (5, 1), (11, 1), (127, 1), (179, 1)]),
  (1402693, 2, [(2, 2), (3, 1), (41, 1), (2851, 1)]),
  (10163913479, 11, [(2, 1), (3623, 1), (1402693, 1)]),
  (147762974157703, 3, [(2, 1), (3, 1), (2423, 1), (10163913479, 1)]),
  (350198248753756111, 3, [(2, 1), (3, 1), (5, 1), (79, 1), (147762974157703, 1)]),
  (3515125483144612879939295539, 3, [(2, 1), (3, 1), (223, 1), (7501891, 1), (350198248753756111, 1)]),
  (3424174806894843538223472533178070906935774226416653, 2, [(2, 2), (7, 1), (34790211039550090031431, 1), (3515125483144612879939295539, 1)]),
  (71454550261487926681915067692468190220587342112239378459740005473418550273, 17, [(2, 10), (3, 5), (42689, 1), (1964498722513, 1), (3424174806894843538223472533178070906935774226416653, 1)]),
  (100000000000000000000000000000000000000000000000000000000000000000000000340111043000000000000000000000000000000000000000000000000000000000000000000000001, 11, [(2, 72), (3, 3), (5, 72), (17, 1), (3049, 1), (71454550261487926681915067692468190220587342112239378459740005473418550273, 1)])]

set_option maxRecDepth 100000 in
theorem c77_ok : certOk [] c77 = true := by decide +kernel

theorem w77 : OMA.S_oeis_a113576.IsOddPalindromicPrime 77 100000000000000000000000000000000000000000000000000000000000000000000000340111043000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c77_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c78 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (24228037, 2, [(2, 2), (3, 2), (7, 1), (79, 1), (1217, 1)]),
  (46469374967, 5, [(2, 1), (7, 1), (137, 1), (24228037, 1)]),
  (11383, 5, [(2, 1), (3, 1), (7, 1), (271, 1)]),
  (41077, 2, [(2, 2), (3, 2), (7, 1), (163, 1)]),
  (164309, 2, [(2, 2), (41077, 1)]),
  (49545024402031, 3, [(2, 1), (3, 1), (5, 1), (883, 1), (11383, 1), (164309, 1)]),
  (415153, 5, [(2, 4), (3, 3), (31, 2)]),
  (15551, 7, [(2, 1), (5, 2), (311, 1)]),
  (672114221, 2, [(2, 2), (5, 1), (2161, 1), (15551, 1)]),
  (86030620289, 3, [(2, 7), (672114221, 1)]),
  (1571498284612925549, 2, [(2, 2), (11, 1), (415153, 1), (86030620289, 1)]),
  (406729, 13, [(2, 3), (3, 3), (7, 1), (269, 1)]),
  (52453, 2, [(2, 2), (3, 2), (31, 1), (47, 1)]),
  (1153967, 5, [(2, 1), (11, 1), (52453, 1)]),
  (15821030232295317637, 2, [(2, 2), (3, 1), (463, 1), (6067, 1), (406729, 1), (1153967, 1)]),
  (559477059893325979263680527351, 6, [(2, 1), (3, 2), (5, 2), (103, 1), (137, 1), (5569, 1), (15821030232295317637, 1)]),
  (400316401500073196399751479021526898071693720337161691, 2, [(2, 1), (3, 2), (5, 1), (5059, 1), (1571498284612925549, 1), (559477059893325979263680527351, 1)]),
  (10000000000000000000000000000000000000000000000000000000000000000000000005901310950000000000000000000000000000000000000000000000000000000000000000000000001, 6, [(2, 73), (5, 74), (7, 1), (31, 1), (46469374967, 1), (49545024402031, 1), (400316401500073196399751479021526898071693720337161691, 1)])]

set_option maxRecDepth 100000 in
theorem c78_ok : certOk [] c78 = true := by decide +kernel

theorem w78 : OMA.S_oeis_a113576.IsOddPalindromicPrime 78 10000000000000000000000000000000000000000000000000000000000000000000000005901310950000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c78_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c79 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (35407, 6, [(2, 1), (3, 2), (7, 1), (281, 1)]),
  (155171, 2, [(2, 1), (5, 1), (59, 1), (263, 1)]),
  (3103421, 2, [(2, 2), (5, 1), (155171, 1)]),
  (93102631, 3, [(2, 1), (3, 1), (5, 1), (3103421, 1)]),
  (104971, 2, [(2, 1), (3, 1), (5, 1), (3499, 1)]),
  (10939, 3, [(2, 1), (3, 1), (1823, 1)]),
  (2275313, 3, [(2, 4), (13, 1), (10939, 1)]),
  (4550627, 2, [(2, 1), (2275313, 1)]),
  (408713, 5, [(2, 3), (47, 1), (1087, 1)]),
  (61306951, 3, [(2, 1), (3, 1), (5, 2), (408713, 1)]),
  (20774683, 2, [(2, 1), (3, 2), (241, 1), (4789, 1)]),
  (22279, 3, [(2, 1), (3, 1), (47, 1), (79, 1)]),
  (49860403, 2, [(2, 1), (3, 1), (373, 1), (22279, 1)]),
  (18211, 7, [(2, 1), (3, 1), (5, 1), (607, 1)]),
  (109267, 2, [(2, 1), (3, 1), (18211, 1)]),
  (132199302359, 11, [(2, 1), (47, 1), (61, 1), (211, 1), (109267, 1)]),
  (35927278413709982151434227, 3, [(2, 1), (3, 1), (59, 1), (89, 1), (173, 1), (49860403, 1), (132199302359, 1)]),
  (20634361214417357550159090478009783487, 5, [(2, 1), (23, 1), (601, 1), (20774683, 1), (35927278413709982151434227, 1)]),
  (8393509108602956719940853883878931824982429663689643621413811, 3, [(2, 1), (3, 1), (5, 1), (463, 1), (104971, 1), (4550627, 1), (61306951, 1), (20634361214417357550159090478009783487, 1)]),
  (1000000000000000000000000000000000000000000000000000000000000000000000000081343431800000000000000000000000000000000000000000000000000000000000000000000000001, 7, [(2, 75), (3, 2), (5, 74), (19, 1), (53, 1), (127, 1), (157, 1), (35407, 1), (93102631, 1), (8393509108602956719940853883878931824982429663689643621413811, 1)])]

set_option maxRecDepth 100000 in
theorem c79_ok : certOk [] c79 = true := by decide +kernel

theorem w79 : OMA.S_oeis_a113576.IsOddPalindromicPrime 79 1000000000000000000000000000000000000000000000000000000000000000000000000081343431800000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c79_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c80 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (1002243719, 7, [(2, 1), (7, 1), (73, 1), (389, 1), (2521, 1)]),
  (164367969917, 2, [(2, 2), (41, 1), (1002243719, 1)]),
  (89767, 3, [(2, 1), (3, 2), (4987, 1)]),
  (192726696923, 2, [(2, 1), (227, 1), (4729, 1), (89767, 1)]),
  (385453393847, 5, [(2, 1), (192726696923, 1)]),
  (31284917, 3, [(2, 2), (13, 1), (163, 1), (3691, 1)]),
  (761162030611, 2, [(2, 1), (3, 1), (5, 1), (811, 1), (31284917, 1)]),
  (20231759185192807330257551287, 3, [(2, 1), (3, 3), (1277, 1), (385453393847, 1), (761162030611, 1)]),
  (17393, 3, [(2, 4), (1087, 1)]),
  (521791, 3, [(2, 1), (3, 1), (5, 1), (17393, 1)]),
  (42407, 5, [(2, 1), (7, 1), (13, 1), (233, 1)]),
  (4210845473, 3, [(2, 5), (29, 1), (107, 1), (42407, 1)]),
  (146941, 6, [(2, 2), (3, 1), (5, 1), (31, 1), (79, 1)]),
  (40529, 3, [(2, 4), (17, 1), (149, 1)]),
  (34530709, 2, [(2, 2), (3, 1), (71, 1), (40529, 1)]),
  (345307091, 2, [(2, 1), (5, 1), (34530709, 1)]),
  (8030481801025011109, 7, [(2, 2), (3, 1), (11, 2), (109, 1), (146941, 1), (345307091, 1)]),
  (4587550293016944992164745085157712621, 2, [(2, 2), (5, 1), (13, 1), (521791, 1), (4210845473, 1), (8030481801025011109, 1)]),
  (100000000000000000000000000000000000000000000000000000000000000000000000000605202506000000000000000000000000000000000000000000000000000000000000000000000000001, 11, [(2, 76), (3, 2), (5, 75), (53, 1), (6871, 1), (164367969917, 1), (20231759185192807330257551287, 1), (4587550293016944992164745085157712621, 1)])]

set_option maxRecDepth 100000 in
theorem c80_ok : certOk [] c80 = true := by decide +kernel

theorem w80 : OMA.S_oeis_a113576.IsOddPalindromicPrime 80 100000000000000000000000000000000000000000000000000000000000000000000000000605202506000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c80_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c81 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (11717, 2, [(2, 2), (29, 1), (101, 1)]),
  (11831, 7, [(2, 1), (5, 1), (7, 1), (13, 2)]),
  (831742963, 3, [(2, 1), (3, 1), (11717, 1), (11831, 1)]),
  (28867, 3, [(2, 1), (3, 1), (17, 1), (283, 1)]),
  (36892027, 3, [(2, 1), (3, 2), (71, 1), (28867, 1)]),
  (885408649, 7, [(2, 3), (3, 1), (36892027, 1)]),
  (48973, 5, [(2, 2), (3, 1), (7, 1), (11, 1), (53, 1)]),
  (15624641, 3, [(2, 6), (5, 1), (157, 1), (311, 1)]),
  (781232051, 2, [(2, 1), (5, 2), (15624641, 1)]),
  (9947412080741981, 7, [(2, 2), (5, 1), (13, 1), (48973, 1), (781232051, 1)]),
  (47911, 3, [(2, 1), (3, 1), (5, 1), (1597, 1)]),
  (618083, 2, [(2, 1), (43, 1), (7187, 1)]),
  (633473, 3, [(2, 7), (7, 2), (101, 1)]),
  (5858204905979159, 13, [(2, 1), (7481, 1), (618083, 1), (633473, 1)]),
  (561344910500734973699, 2, [(2, 1), (47911, 1), (5858204905979159, 1)]),
  (15569, 3, [(2, 4), (7, 1), (139, 1)]),
  (31139, 2, [(2, 1), (15569, 1)]),
  (142151, 11, [(2, 1), (5, 2), (2843, 1)]),
  (37307, 2, [(2, 1), (23, 1), (811, 1)]),
  (223843, 3, [(2, 1), (3, 1), (37307, 1)]),
  (1182786413, 2, [(2, 2), (1321, 1), (223843, 1)]),
  (31272974479351519, 3, [(2, 1), (3, 1), (31, 1), (142151, 1), (1182786413, 1)]),
  (25319037960125700703667, 2, [(2, 1), (13, 1), (31139, 1), (31272974479351519, 1)]),
  (10000000000000000000000000000000000000000000000000000000000000000000000000006141914160000000000000000000000000000000000000000000000000000000000000000000000000001, 3, [(2, 79), (5, 76), (7, 1), (23, 1), (7457, 1), (831742963, 1), (885408649, 1), (9947412080741981, 1), (561344910500734973699, 1), (25319037960125700703667, 1)])]

set_option maxRecDepth 100000 in
theorem c81_ok : certOk [] c81 = true := by decide +kernel

theorem w81 : OMA.S_oeis_a113576.IsOddPalindromicPrime 81 10000000000000000000000000000000000000000000000000000000000000000000000000006141914160000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c81_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c82 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (33911, 11, [(2, 1), (5, 1), (3391, 1)]),
  (11173, 5, [(2, 2), (3, 1), (7, 2), (19, 1)]),
  (110533, 5, [(2, 2), (3, 1), (61, 1), (151, 1)]),
  (355474129, 7, [(2, 4), (3, 1), (67, 1), (110533, 1)]),
  (135097942726451, 6, [(2, 1), (5, 2), (11, 1), (691, 1), (355474129, 1)]),
  (270195885452903, 5, [(2, 1), (135097942726451, 1)]),
  (187171714946247683579, 2, [(2, 1), (31, 1), (11173, 1), (270195885452903, 1)]),
  (22271, 7, [(2, 1), (5, 1), (17, 1), (131, 1)]),
  (44543, 5, [(2, 1), (22271, 1)]),
  (152069803, 3, [(2, 1), (3, 1), (569, 1), (44543, 1)]),
  (205842127, 5, [(2, 1), (3, 1), (7, 1), (881, 1), (5563, 1)]),
  (3293474033, 3, [(2, 4), (205842127, 1)]),
  (4691867, 2, [(2, 1), (431, 1), (5443, 1)]),
  (5453917421, 2, [(2, 2), (5, 1), (7, 1), (31, 1), (197, 1), (6379, 1)]),
  (135148073692381, 2, [(2, 2), (3, 1), (5, 1), (7, 1), (59, 1), (5453917421, 1)]),
  (23592215384800600084081, 7, [(2, 4), (3, 1), (5, 1), (109, 1), (6673, 1), (135148073692381, 1)]),
  (121760690502922060826166556149701, 10, [(2, 2), (5, 2), (11, 1), (4691867, 1), (23592215384800600084081, 1)]),
  (5662846193909899204903354193410294109, 2, [(2, 2), (7, 1), (11, 1), (151, 1), (121760690502922060826166556149701, 1)]),
  (1608248319070411374192552590928523526957, 2, [(2, 2), (71, 1), (5662846193909899204903354193410294109, 1)]),
  (3221887148027493278044262901209296090153277222796824706173, 2, [(2, 2), (152069803, 1), (3293474033, 1), (1608248319070411374192552590928523526957, 1)]),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000039908099300000000000000000000000000000000000000000000000000000000000000000000000000001, 7, [(2, 77), (3, 1), (5, 77), (163, 1), (33911, 1), (187171714946247683579, 1), (3221887148027493278044262901209296090153277222796824706173, 1)])]

set_option maxRecDepth 100000 in
theorem c82_ok : certOk [] c82 = true := by decide +kernel

theorem w82 : OMA.S_oeis_a113576.IsOddPalindromicPrime 82 1000000000000000000000000000000000000000000000000000000000000000000000000000039908099300000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c82_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c83 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (26029, 6, [(2, 2), (3, 3), (241, 1)]),
  (1639223, 5, [(2, 1), (13, 1), (67, 1), (941, 1)]),
  (59012029, 2, [(2, 2), (3, 2), (1639223, 1)]),
  (590120291, 6, [(2, 1), (5, 1), (59012029, 1)]),
  (33046736297, 3, [(2, 3), (7, 1), (590120291, 1)]),
  (24847, 3, [(2, 1), (3, 1), (41, 1), (101, 1)]),
  (4720931, 2, [(2, 1), (5, 1), (19, 1), (24847, 1)]),
  (184199, 13, [(2, 1), (7, 1), (59, 1), (223, 1)]),
  (805185036323, 2, [(2, 1), (17, 1), (83, 1), (1549, 1), (184199, 1)]),
  (15204891994853506853, 2, [(2, 2), (4720931, 1), (805185036323, 1)]),
  (2808251, 2, [(2, 1), (5, 3), (47, 1), (239, 1)]),
  (12332473, 10, [(2, 3), (3, 1), (41, 1), (83, 1), (151, 1)]),
  (71319511, 3, [(2, 1), (3, 2), (5, 1), (139, 1), (5701, 1)]),
  (387857, 3, [(2, 4), (7, 1), (3463, 1)]),
  (971281, 14, [(2, 4), (3, 2), (5, 1), (19, 1), (71, 1)]),
  (5827687, 6, [(2, 1), (3, 1), (971281, 1)]),
  (2766618456833017, 5, [(2, 3), (3, 2), (17, 1), (387857, 1), (5827687, 1)]),
  (560211005225130068077849615811332649147981, 3, [(2, 2), (5, 1), (4099, 1), (2808251, 1), (12332473, 1), (71319511, 1), (2766618456833017, 1)]),
  (100000000000000000000000000000000000000000000000000000000000000000000000000000592525295000000000000000000000000000000000000000000000000000000000000000000000000000001, 31, [(2, 78), (3, 3), (5, 79), (7, 2), (11, 1), (53, 1), (3539, 1), (26029, 1), (33046736297, 1), (15204891994853506853, 1), (560211005225130068077849615811332649147981, 1)])]

set_option maxRecDepth 100000 in
theorem c83_ok : certOk [] c83 = true := by decide +kernel

theorem w83 : OMA.S_oeis_a113576.IsOddPalindromicPrime 83 100000000000000000000000000000000000000000000000000000000000000000000000000000592525295000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c83_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c84 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (1354333, 2, [(2, 2), (3, 1), (7, 1), (23, 1), (701, 1)]),
  (29443, 2, [(2, 1), (3, 1), (7, 1), (701, 1)]),
  (4579451, 2, [(2, 1), (5, 2), (67, 1), (1367, 1)]),
  (54953413, 2, [(2, 2), (3, 1), (4579451, 1)]),
  (15733, 6, [(2, 2), (3, 2), (19, 1), (23, 1)]),
  (249827, 2, [(2, 1), (23, 1), (5431, 1)]),
  (11131, 2, [(2, 1), (3, 1), (5, 1), (7, 1), (53, 1)]),
  (30365369, 3, [(2, 3), (11, 1), (31, 1), (11131, 1)]),
  (80920614563770650763, 2, [(2, 1), (3, 1), (113, 1), (15733, 1), (249827, 1), (30365369, 1)]),
  (169965739, 11, [(2, 1), (3, 2), (2539, 1), (3719, 1)]),
  (16823, 5, [(2, 1), (13, 1), (647, 1)]),
  (26106799, 3, [(2, 1), (3, 1), (17, 1), (19, 2), (709, 1)]),
  (626563177, 5, [(2, 3), (3, 1), (26106799, 1)]),
  (337301514453473, 3, [(2, 5), (16823, 1), (626563177, 1)]),
  (318412629644078513, 3, [(2, 4), (59, 1), (337301514453473, 1)]),
  (194366918401533438162211701573841448347723, 11, [(2, 1), (3, 1), (137, 1), (359, 1), (383, 1), (3637, 1), (8737, 1), (169965739, 1), (318412629644078513, 1)]),
  (130040655830013488802530860190560843624002885215151876249196385483455788618011, 6, [(2, 1), (5, 1), (7, 1), (73, 1), (29443, 1), (54953413, 1), (80920614563770650763, 1), (194366918401533438162211701573841448347723, 1)]),
  (10000000000000000000000000000000000000000000000000000000000000000000000000000004152625140000000000000000000000000000000000000000000000000000000000000000000000000000001, 3, [(2, 80), (5, 79), (17, 1), (167, 1), (1354333, 1), (130040655830013488802530860190560843624002885215151876249196385483455788618011, 1)])]

set_option maxRecDepth 100000 in
theorem c84_ok : certOk [] c84 = true := by decide +kernel

theorem w84 : OMA.S_oeis_a113576.IsOddPalindromicPrime 84 10000000000000000000000000000000000000000000000000000000000000000000000000000004152625140000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c84_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c85 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (20899, 2, [(2, 1), (3, 5), (43, 1)]),
  (8777581, 6, [(2, 2), (3, 1), (5, 1), (7, 1), (20899, 1)]),
  (97021, 2, [(2, 2), (3, 2), (5, 1), (7, 2), (11, 1)]),
  (27942049, 13, [(2, 5), (3, 2), (97021, 1)]),
  (111768197, 2, [(2, 2), (27942049, 1)]),
  (1564754759, 7, [(2, 1), (7, 1), (111768197, 1)]),
  (540517, 2, [(2, 2), (3, 1), (31, 1), (1453, 1)]),
  (1637766511, 15, [(2, 1), (3, 1), (5, 1), (101, 1), (540517, 1)]),
  (9826599067, 2, [(2, 1), (3, 1), (1637766511, 1)]),
  (1754743, 3, [(2, 1), (3, 1), (11, 2), (2417, 1)]),
  (2733461, 2, [(2, 2), (5, 1), (97, 1), (1409, 1)]),
  (11465557949, 2, [(2, 2), (13, 1), (31, 1), (137, 1), (193, 1), (269, 1)]),
  (22931115899, 2, [(2, 1), (11465557949, 1)]),
  (659937550210498059361063, 3, [(2, 1), (3, 1), (1754743, 1), (2733461, 1), (22931115899, 1)]),
  (333701, 2, [(2, 2), (5, 2), (47, 1), (71, 1)]),
  (2002207, 3, [(2, 1), (3, 1), (333701, 1)]),
  (13807, 5, [(2, 1), (3, 2), (13, 1), (59, 1)]),
  (3286067, 2, [(2, 1), (7, 1), (17, 1), (13807, 1)]),
  (710573725785853, 2, [(2, 2), (3, 3), (2002207, 1), (3286067, 1)]),
  (63320645852228932537, 5, [(2, 3), (3, 1), (47, 1), (79, 1), (710573725785853, 1)]),
  (22172357351616483017155921, 11, [(2, 4), (3, 1), (5, 1), (1459, 1), (63320645852228932537, 1)]),
  (252870075355282455874171850503211449957012087189601982501390785414454053507307952417, 5, [(2, 5), (3, 1), (181, 1), (7369, 1), (8777581, 1), (1564754759, 1), (9826599067, 1), (659937550210498059361063, 1), (22172357351616483017155921, 1)]),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000028628268200000000000000000000000000000000000000000000000000000000000000000000000000000001, 11, [(2, 81), (3, 2), (5, 80), (13, 3), (252870075355282455874171850503211449957012087189601982501390785414454053507307952417, 1)])]

set_option maxRecDepth 100000 in
theorem c85_ok : certOk [] c85 = true := by decide +kernel

theorem w85 : OMA.S_oeis_a113576.IsOddPalindromicPrime 85 1000000000000000000000000000000000000000000000000000000000000000000000000000000028628268200000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c85_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c86 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (66179, 2, [(2, 1), (7, 1), (29, 1), (163, 1)]),
  (794149, 6, [(2, 2), (3, 1), (66179, 1)]),
  (118253, 3, [(2, 2), (17, 1), (37, 1), (47, 1)]),
  (55763, 2, [(2, 1), (7, 2), (569, 1)]),
  (3122729, 3, [(2, 3), (7, 1), (55763, 1)]),
  (1667487322337, 3, [(2, 5), (11, 1), (37, 1), (41, 1), (3122729, 1)]),
  (50024619670111, 6, [(2, 1), (3, 1), (5, 1), (1667487322337, 1)]),
  (71081, 3, [(2, 3), (5, 1), (1777, 1)]),
  (935852447, 5, [(2, 1), (29, 1), (227, 1), (71081, 1)]),
  (831559, 3, [(2, 1), (3, 1), (7, 1), (13, 1), (1523, 1)]),
  (5880785249, 3, [(2, 5), (13, 1), (17, 1), (831559, 1)]),
  (15269, 2, [(2, 2), (11, 1), (347, 1)]),
  (30539, 2, [(2, 1), (15269, 1)]),
  (902639, 11, [(2, 1), (11, 1), (89, 1), (461, 1)]),
  (226562061043, 12, [(2, 1), (3, 4), (31, 1), (131, 1), (521, 1), (661, 1)]),
  (136535625025262493317461787, 2, [(2, 1), (17, 1), (643, 1), (30539, 1), (902639, 1), (226562061043, 1)]),
  (87165910828050600124504911316519461188445857477, 2, [(2, 2), (29, 1), (935852447, 1), (5880785249, 1), (136535625025262493317461787, 1)]),
  (522995464968303600747029467899116767130675144863, 3, [(2, 1), (3, 1), (87165910828050600124504911316519461188445857477, 1)]),
  (3687118028026540385266557748688773208271259771284151, 3, [(2, 1), (3, 1), (5, 2), (47, 1), (522995464968303600747029467899116767130675144863, 1)]),
  (40578268946784217778792469164822619947607182856803369243861796367421, 2, [(2, 2), (5, 1), (11, 1), (50024619670111, 1), (3687118028026540385266557748688773208271259771284151, 1)]),
  (521885081627220699659315567314631386530019295059199265210621748274792478393881, 3, [(2, 3), (5, 1), (2719, 1), (118253, 1), (40578268946784217778792469164822619947607182856803369243861796367421, 1)]),
  (100000000000000000000000000000000000000000000000000000000000000000000000000000000985666589000000000000000000000000000000000000000000000000000000000000000000000000000000001, 7, [(2, 81), (3, 2), (5, 81), (17, 1), (19, 1), (83, 1), (794149, 1), (521885081627220699659315567314631386530019295059199265210621748274792478393881, 1)])]

set_option maxRecDepth 100000 in
theorem c86_ok : certOk [] c86 = true := by decide +kernel

theorem w86 : OMA.S_oeis_a113576.IsOddPalindromicPrime 86 100000000000000000000000000000000000000000000000000000000000000000000000000000000985666589000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c86_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c87 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (134747201, 3, [(2, 6), (5, 2), (7, 1), (53, 1), (227, 1)]),
  (180383383034681, 11, [(2, 3), (5, 1), (7, 2), (683, 1), (134747201, 1)]),
  (360766766069363, 2, [(2, 1), (180383383034681, 1)]),
  (444817, 10, [(2, 4), (3, 2), (3089, 1)]),
  (983377, 5, [(2, 4), (3, 2), (6829, 1)]),
  (3626235070104611, 2, [(2, 1), (5, 1), (829, 1), (444817, 1), (983377, 1)]),
  (22349, 2, [(2, 2), (37, 1), (151, 1)]),
  (49547, 2, [(2, 1), (7, 1), (3539, 1)]),
  (26259911, 17, [(2, 1), (5, 1), (53, 1), (49547, 1)]),
  (4900470970340651, 2, [(2, 1), (5, 2), (167, 1), (22349, 1), (26259911, 1)]),
  (48259838115914731049, 3, [(2, 3), (1231, 1), (4900470970340651, 1)]),
  (868677086086465158883, 3, [(2, 1), (3, 2), (48259838115914731049, 1)]),
  (12941, 2, [(2, 2), (5, 1), (647, 1)]),
  (12668783, 7, [(2, 1), (7, 1), (19, 1), (97, 1), (491, 1)]),
  (16417, 10, [(2, 5), (3, 3), (19, 1)]),
  (118694911, 3, [(2, 1), (3, 1), (5, 1), (241, 1), (16417, 1)]),
  (7967051, 7, [(2, 1), (5, 2), (7, 1), (13, 1), (17, 1), (103, 1)]),
  (42081963383, 5, [(2, 1), (19, 1), (139, 1), (7967051, 1)]),
  (4376524191833, 3, [(2, 3), (13, 1), (42081963383, 1)]),
  (170331183004566924594361446871979, 2, [(2, 1), (12941, 1), (12668783, 1), (118694911, 1), (4376524191833, 1)]),
  (8129883010983471947838670601530043982667089420583237807207954277537946228953765362843, 2, [(2, 1), (3, 1), (7, 1), (360766766069363, 1), (3626235070104611, 1), (868677086086465158883, 1), (170331183004566924594361446871979, 1)]),
  (10000000000000000000000000000000000000000000000000000000000000000000000000000000009257775290000000000000000000000000000000000000000000000000000000000000000000000000000000001, 13, [(2, 82), (3, 2), (5, 82), (79, 1), (173, 1), (8129883010983471947838670601530043982667089420583237807207954277537946228953765362843, 1)])]

set_option maxRecDepth 100000 in
theorem c87_ok : certOk [] c87 = true := by decide +kernel

theorem w87 : OMA.S_oeis_a113576.IsOddPalindromicPrime 87 10000000000000000000000000000000000000000000000000000000000000000000000000000000009257775290000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c87_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c88 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (114577, 15, [(2, 4), (3, 1), (7, 1), (11, 1), (31, 1)]),
  (653088901, 2, [(2, 2), (3, 1), (5, 2), (19, 1), (114577, 1)]),
  (199845203707, 2, [(2, 1), (3, 2), (17, 1), (653088901, 1)]),
  (2834197, 2, [(2, 2), (3, 1), (257, 1), (919, 1)]),
  (1579852189, 7, [(2, 2), (3, 4), (641, 1), (7607, 1)]),
  (2053339837492335958281271, 6, [(2, 1), (3, 1), (5, 1), (2543, 1), (6011, 1), (2834197, 1), (1579852189, 1)]),
  (1129336910620784777054699051, 2, [(2, 1), (5, 2), (11, 1), (2053339837492335958281271, 1)]),
  (89115641, 3, [(2, 3), (5, 1), (271, 1), (8221, 1)]),
  (178231283, 2, [(2, 1), (89115641, 1)]),
  (356462567, 5, [(2, 1), (178231283, 1)]),
  (49191834247, 17, [(2, 1), (3, 1), (23, 1), (356462567, 1)]),
  (1080744598406591, 19, [(2, 1), (5, 1), (13, 3), (49191834247, 1)]),
  (64844675904395461, 6, [(2, 2), (3, 1), (5, 1), (1080744598406591, 1)]),
  (121259, 2, [(2, 1), (19, 1), (3191, 1)]),
  (1697627, 5, [(2, 1), (7, 1), (121259, 1)]),
  (1087409, 3, [(2, 4), (7, 2), (19, 1), (73, 1)]),
  (23546754487, 3, [(2, 1), (3, 3), (401, 1), (1087409, 1)]),
  (1081456254770650861452043, 11, [(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (1889, 1), (1697627, 1), (23546754487, 1)]),
  (13744829347695299815856942340662541441857309, 2, [(2, 2), (7, 2), (64844675904395461, 1), (1081456254770650861452043, 1)]),
  (27489658695390599631713884681325082883714619, 2, [(2, 1), (13744829347695299815856942340662541441857309, 1)]),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000053665663500000000000000000000000000000000000000000000000000000000000000000000000000000000001, 6, [(2, 83), (5, 84), (7, 1), (43, 1), (1019, 1), (1051, 1), (199845203707, 1), (1129336910620784777054699051, 1), (27489658695390599631713884681325082883714619, 1)])]

set_option maxRecDepth 100000 in
theorem c88_ok : certOk [] c88 = true := by decide +kernel

theorem w88 : OMA.S_oeis_a113576.IsOddPalindromicPrime 88 1000000000000000000000000000000000000000000000000000000000000000000000000000000000053665663500000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c88_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c89 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (82793, 3, [(2, 3), (79, 1), (131, 1)]),
  (89416441, 51, [(2, 3), (3, 3), (5, 1), (82793, 1)]),
  (1072997293, 2, [(2, 2), (3, 1), (89416441, 1)]),
  (52361, 6, [(2, 3), (5, 1), (7, 1), (11, 1), (17, 1)]),
  (104723, 2, [(2, 1), (52361, 1)]),
  (3452893, 5, [(2, 2), (3, 1), (167, 1), (1723, 1)]),
  (13811573, 2, [(2, 2), (3452893, 1)]),
  (994433257, 5, [(2, 3), (3, 2), (13811573, 1)]),
  (15910932113, 3, [(2, 4), (994433257, 1)]),
  (99974432620181941, 2, [(2, 2), (3, 1), (5, 1), (104723, 1), (15910932113, 1)]),
  (58579, 2, [(2, 1), (3, 1), (13, 1), (751, 1)]),
  (2450062759, 7, [(2, 1), (3, 1), (11, 1), (13, 1), (967, 1), (2953, 1)]),
  (171405937132218590392163473, 5, [(2, 4), (3, 1), (17, 1), (251, 1), (1543, 1), (3779, 1), (58579, 1), (2450062759, 1)]),
  (12379, 2, [(2, 1), (3, 1), (2063, 1)]),
  (5324251, 2, [(2, 1), (3, 1), (5, 3), (31, 1), (229, 1)]),
  (18624229999, 3, [(2, 1), (3, 1), (11, 1), (53, 1), (5324251, 1)]),
  (510049, 13, [(2, 5), (3, 2), (7, 1), (11, 1), (23, 1)]),
  (6120589, 6, [(2, 2), (3, 1), (510049, 1)]),
  (19691965177002902923, 2, [(2, 1), (3, 1), (23, 1), (79, 1), (179, 1), (241, 1), (6841, 1), (6120589, 1)]),
  (54479635644489182653857649807514197, 5, [(2, 2), (3, 1), (12379, 1), (18624229999, 1), (19691965177002902923, 1)]),
  (112057596027185854429699695032853939315828723941457347907914173, 2, [(2, 2), (3, 1), (171405937132218590392163473, 1), (54479635644489182653857649807514197, 1)]),
  (100000000000000000000000000000000000000000000000000000000000000000000000000000000000133393331000000000000000000000000000000000000000000000000000000000000000000000000000000000001, 22, [(2, 84), (3, 1), (5, 84), (47, 1), (59, 1), (1072997293, 1), (99974432620181941, 1), (112057596027185854429699695032853939315828723941457347907914173, 1)])]

set_option maxRecDepth 100000 in
theorem c89_ok : certOk [] c89 = true := by decide +kernel

theorem w89 : OMA.S_oeis_a113576.IsOddPalindromicPrime 89 100000000000000000000000000000000000000000000000000000000000000000000000000000000000133393331000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c89_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c90 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (81233, 3, [(2, 4), (5077, 1)]),
  (1624661, 2, [(2, 2), (5, 1), (81233, 1)]),
  (7173761977, 11, [(2, 3), (3, 3), (73, 1), (601, 1), (757, 1)]),
  (28849759, 3, [(2, 1), (3, 1), (7, 1), (151, 1), (4549, 1)]),
  (34965907909, 6, [(2, 2), (3, 1), (101, 1), (28849759, 1)]),
  (11699, 2, [(2, 1), (5849, 1)]),
  (46811, 2, [(2, 1), (5, 1), (31, 1), (151, 1)]),
  (12917, 2, [(2, 2), (3229, 1)]),
  (568349, 2, [(2, 2), (11, 1), (12917, 1)]),
  (1136699, 2, [(2, 1), (568349, 1)]),
  (9093593, 3, [(2, 3), (1136699, 1)]),
  (109123117, 2, [(2, 2), (3, 1), (9093593, 1)]),
  (1103363041655593, 5, [(2, 3), (3, 3), (46811, 1), (109123117, 1)]),
  (9808308720665466461891938801, 7, [(2, 4), (3, 2), (5, 2), (83, 1), (2543, 1), (11699, 1), (1103363041655593, 1)]),
  (471901, 2, [(2, 2), (3, 1), (5, 2), (11, 2), (13, 1)]),
  (9671267, 5, [(2, 1), (11, 1), (17, 1), (19, 1), (1361, 1)]),
  (4197329879, 7, [(2, 1), (7, 1), (31, 1), (9671267, 1)]),
  (7992320505118577, 3, [(2, 4), (11, 1), (31, 1), (349, 1), (4197329879, 1)]),
  (20044739826837391117, 2, [(2, 2), (3, 1), (11, 1), (19, 1), (7992320505118577, 1)]),
  (190957015749959479971745181, 3, [(2, 2), (5, 1), (239, 1), (1993, 1), (20044739826837391117, 1)]),
  (9912408735836379141396117492498911, 11, [(2, 1), (5, 1), (11, 1), (471901, 1), (190957015749959479971745181, 1)]),
  (10000000000000000000000000000000000000000000000000000000000000000000000000000000000007147074170000000000000000000000000000000000000000000000000000000000000000000000000000000000001, 7, [(2, 85), (3, 1), (5, 85), (47, 1), (179, 1), (1624661, 1), (7173761977, 1), (34965907909, 1), (9808308720665466461891938801, 1), (9912408735836379141396117492498911, 1)])]

set_option maxRecDepth 100000 in
theorem c90_ok : certOk [] c90 = true := by decide +kernel

theorem w90 : OMA.S_oeis_a113576.IsOddPalindromicPrime 90 10000000000000000000000000000000000000000000000000000000000000000000000000000000000007147074170000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c90_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c91 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (24551, 7, [(2, 1), (5, 2), (491, 1)]),
  (11195257, 5, [(2, 3), (3, 1), (19, 1), (24551, 1)]),
  (39832099, 2, [(2, 1), (3, 1), (1993, 1), (3331, 1)]),
  (14767, 3, [(2, 1), (3, 1), (23, 1), (107, 1)]),
  (2569459, 2, [(2, 1), (3, 1), (29, 1), (14767, 1)]),
  (56528099, 2, [(2, 1), (11, 1), (2569459, 1)]),
  (26794318927, 5, [(2, 1), (3, 1), (79, 1), (56528099, 1)]),
  (4455497, 3, [(2, 3), (17, 1), (181, 2)]),
  (1331293, 7, [(2, 2), (3, 1), (19, 1), (5839, 1)]),
  (439326691, 3, [(2, 1), (3, 1), (5, 1), (11, 1), (1331293, 1)]),
  (11523421365376813, 6, [(2, 2), (3, 1), (1279, 1), (1709, 1), (439326691, 1)]),
  (924166247817101295439099, 2, [(2, 1), (3, 2), (4455497, 1), (11523421365376813, 1)]),
  (238434891936812134223287543, 3, [(2, 1), (3, 1), (43, 1), (924166247817101295439099, 1)]),
  (248861, 2, [(2, 2), (5, 1), (23, 1), (541, 1)]),
  (19908881, 3, [(2, 4), (5, 1), (248861, 1)]),
  (11423, 5, [(2, 1), (5711, 1)]),
  (147728327, 5, [(2, 1), (7933, 1), (9311, 1)]),
  (1181826617, 3, [(2, 3), (147728327, 1)]),
  (612314158011559146727, 3, [(2, 1), (3, 1), (11, 1), (79, 1), (8699, 1), (11423, 1), (1181826617, 1)]),
  (391924244062924584804277646957051, 2, [(2, 1), (5, 2), (643, 1), (19908881, 1), (612314158011559146727, 1)]),
  (1065197886604785060642248283353715894893515895468722754235306686982120759993127343235643, 2, [(2, 1), (3, 2), (53, 1), (11195257, 1), (39832099, 1), (26794318927, 1), (238434891936812134223287543, 1), (391924244062924584804277646957051, 1)]),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000016028206100000000000000000000000000000000000000000000000000000000000000000000000000000000000001, 7, [(2, 86), (3, 3), (5, 86), (17, 1), (113, 1), (181, 1), (1065197886604785060642248283353715894893515895468722754235306686982120759993127343235643, 1)])]

set_option maxRecDepth 100000 in
theorem c91_ok : certOk [] c91 = true := by decide +kernel

theorem w91 : OMA.S_oeis_a113576.IsOddPalindromicPrime 91 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000016028206100000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c91_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c92 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (85091, 6, [(2, 1), (5, 1), (67, 1), (127, 1)]),
  (16553, 3, [(2, 3), (2069, 1)]),
  (30747307, 3, [(2, 1), (3, 1), (47, 1), (107, 1), (1019, 1)]),
  (214781192909363, 2, [(2, 1), (211, 1), (16553, 1), (30747307, 1)]),
  (10163, 2, [(2, 1), (5081, 1)]),
  (3539089, 13, [(2, 4), (3, 2), (7, 1), (3511, 1)]),
  (7835543047, 3, [(2, 1), (3, 3), (41, 1), (3539089, 1)]),
  (12853, 5, [(2, 2), (3, 3), (7, 1), (17, 1)]),
  (16400429, 2, [(2, 2), (11, 1), (29, 1), (12853, 1)]),
  (1782890636591, 7, [(2, 1), (5, 1), (7, 1), (1553, 1), (16400429, 1)]),
  (3762469373323, 2, [(2, 1), (3, 1), (11, 1), (29, 1), (251, 1), (1483, 1), (5281, 1)]),
  (20999149, 6, [(2, 2), (3, 1), (17, 1), (79, 1), (1303, 1)]),
  (824067037, 5, [(2, 2), (3, 2), (13, 1), (41, 1), (67, 1), (641, 1)]),
  (588360020862351443, 2, [(2, 1), (17, 1), (20999149, 1), (824067037, 1)]),
  (1176720041724702887, 5, [(2, 1), (588360020862351443, 1)]),
  (123305181971669467874002999179244410710567713616461, 6, [(2, 2), (3, 1), (5, 1), (7, 1), (13, 1), (2861, 1), (1782890636591, 1), (3762469373323, 1), (1176720041724702887, 1)]),
  (19638230383113531130340922353083505512328540740982112583468053443, 2, [(2, 1), (10163, 1), (7835543047, 1), (123305181971669467874002999179244410710567713616461, 1)]),
  (733918523406639651108642118085958231204381266856679712224310165230665615801104767, 3, [(2, 1), (3, 1), (29, 1), (214781192909363, 1), (19638230383113531130340922353083505512328540740982112583468053443, 1)]),
  (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000938151839000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, 38, [(2, 87), (3, 1), (5, 87), (7, 1), (17, 1), (23, 2), (61, 1), (139, 1), (85091, 1), (733918523406639651108642118085958231204381266856679712224310165230665615801104767, 1)])]

set_option maxRecDepth 100000 in
theorem c92_ok : certOk [] c92 = true := by decide +kernel

theorem w92 : OMA.S_oeis_a113576.IsOddPalindromicPrime 92 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000938151839000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c92_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c93 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (85453, 2, [(2, 2), (3, 1), (7121, 1)]),
  (38767, 5, [(2, 1), (3, 1), (7, 1), (13, 1), (71, 1)]),
  (6408805373, 2, [(2, 2), (37, 1), (1117, 1), (38767, 1)]),
  (1825048323679957, 11, [(2, 2), (3, 1), (19, 1), (1249, 1), (6408805373, 1)]),
  (208055508899515099, 3, [(2, 1), (3, 1), (19, 1), (1825048323679957, 1)]),
  (15991, 12, [(2, 1), (3, 1), (5, 1), (13, 1), (41, 1)]),
  (28901, 3, [(2, 2), (5, 2), (17, 2)]),
  (57803, 2, [(2, 1), (28901, 1)]),
  (590129, 3, [(2, 4), (7, 1), (11, 1), (479, 1)]),
  (478004491, 3, [(2, 1), (3, 4), (5, 1), (590129, 1)]),
  (127160371175531514732487, 3, [(2, 1), (3, 2), (59, 1), (271, 1), (15991, 1), (57803, 1), (478004491, 1)]),
  (4426577, 3, [(2, 4), (7, 1), (11, 1), (3593, 1)]),
  (168209927, 5, [(2, 1), (19, 1), (4426577, 1)]),
  (7401236789, 2, [(2, 2), (11, 1), (168209927, 1)]),
  (355259365873, 5, [(2, 4), (3, 1), (7401236789, 1)]),
  (75079, 3, [(2, 1), (3, 2), (43, 1), (97, 1)]),
  (212623729, 7, [(2, 4), (3, 1), (59, 1), (75079, 1)]),
  (7581736928683, 5, [(2, 1), (3, 2), (7, 1), (283, 1), (212623729, 1)]),
  (767605373607581653, 6, [(2, 2), (3, 1), (11, 1), (13, 1), (59, 1), (7581736928683, 1)]),
  (386873108298221153113, 13, [(2, 3), (3, 2), (7, 1), (767605373607581653, 1)]),
  (45905058572532395343632299450824767, 5, [(2, 1), (167, 1), (355259365873, 1), (386873108298221153113, 1)]),
  (501209543726214784026077252619007439272097144411259897052590155394001, 19, [(2, 4), (3, 3), (5, 3), (23, 1), (257, 1), (269, 1), (127160371175531514732487, 1), (45905058572532395343632299450824767, 1)]),
  (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000007813631870000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, 7, [(2, 88), (3, 2), (5, 88), (37, 1), (337, 1), (85453, 1), (208055508899515099, 1), (501209543726214784026077252619007439272097144411259897052590155394001, 1)])]

set_option maxRecDepth 100000 in
theorem c93_ok : certOk [] c93 = true := by decide +kernel

theorem w93 : OMA.S_oeis_a113576.IsOddPalindromicPrime 93 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000007813631870000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c93_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c94 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (1405097, 5, [(2, 3), (7, 1), (11, 1), (2281, 1)]),
  (16829, 2, [(2, 2), (7, 1), (601, 1)]),
  (19723589, 2, [(2, 2), (293, 1), (16829, 1)]),
  (13049, 3, [(2, 3), (7, 1), (233, 1)]),
  (26099, 2, [(2, 1), (13049, 1)]),
  (1096159, 3, [(2, 1), (3, 1), (7, 1), (26099, 1)]),
  (24247, 3, [(2, 1), (3, 3), (449, 1)]),
  (53682859, 2, [(2, 1), (3, 3), (41, 1), (24247, 1)]),
  (74824097, 3, [(2, 5), (409, 1), (5717, 1)]),
  (779253661116344663, 5, [(2, 1), (97, 1), (53682859, 1), (74824097, 1)]),
  (36929, 3, [(2, 6), (577, 1)]),
  (30029, 2, [(2, 2), (7507, 1)]),
  (169363561, 7, [(2, 3), (3, 1), (5, 1), (47, 1), (30029, 1)]),
  (12508853888339, 2, [(2, 1), (36929, 1), (169363561, 1)]),
  (191702248814608938613913, 3, [(2, 3), (571, 1), (1039, 1), (3229, 1), (12508853888339, 1)]),
  (12637, 2, [(2, 2), (3, 5), (13, 1)]),
  (505481, 3, [(2, 3), (5, 1), (12637, 1)]),
  (3061947113653, 2, [(2, 2), (3, 1), (7, 1), (37, 1), (1949, 1), (505481, 1)]),
  (400539425831176237, 2, [(2, 2), (3, 1), (11, 1), (991, 1), (3061947113653, 1)]),
  (5390459592835969797547, 3, [(2, 1), (3, 1), (2243, 1), (400539425831176237, 1)]),
  (1289699800343562789881905033, 5, [(2, 3), (3, 2), (3323, 1), (5390459592835969797547, 1)]),
  (12816970447791408416316911292684473150254936748691117799242683755645349810707171, 2, [(2, 1), (3, 1), (5, 1), (7, 1), (17, 2), (1096159, 1), (779253661116344663, 1), (191702248814608938613913, 1), (1289699800343562789881905033, 1)]),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000005576169616755000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, 3, [(2, 87), (5, 88), (11, 1), (17, 1), (3011, 1), (1405097, 1), (19723589, 1), (12816970447791408416316911292684473150254936748691117799242683755645349810707171, 1)])]

set_option maxRecDepth 100000 in
theorem c94_ok : certOk [] c94 = true := by decide +kernel

theorem w94 : OMA.S_oeis_a113576.IsOddPalindromicPrime 94 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000005576169616755000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c94_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c95 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (397289, 3, [(2, 3), (53, 1), (937, 1)]),
  (794579, 2, [(2, 1), (397289, 1)]),
  (444964241, 3, [(2, 4), (5, 1), (7, 1), (794579, 1)]),
  (3962851530347, 2, [(2, 1), (61, 1), (73, 1), (444964241, 1)]),
  (713313275462461, 6, [(2, 2), (3, 2), (5, 1), (3962851530347, 1)]),
  (36073, 5, [(2, 3), (3, 3), (167, 1)]),
  (13711, 6, [(2, 1), (3, 1), (5, 1), (457, 1)]),
  (2470831889, 3, [(2, 4), (7, 1), (1609, 1), (13711, 1)]),
  (713042549855177, 3, [(2, 3), (36073, 1), (2470831889, 1)]),
  (4278255299131063, 3, [(2, 1), (3, 1), (713042549855177, 1)]),
  (143535465285847163651, 2, [(2, 1), (5, 2), (11, 1), (61, 1), (4278255299131063, 1)]),
  (23339, 2, [(2, 1), (7, 1), (1667, 1)]),
  (17191834147, 2, [(2, 1), (3, 4), (4547, 1), (23339, 1)]),
  (362234941, 2, [(2, 2), (3, 1), (5, 1), (29, 1), (409, 1), (509, 1)]),
  (3778834904513, 3, [(2, 6), (163, 1), (362234941, 1)]),
  (7240769, 3, [(2, 6), (23, 1), (4919, 1)]),
  (144815381, 2, [(2, 2), (5, 1), (7240769, 1)]),
  (289630763, 2, [(2, 1), (144815381, 1)]),
  (908419, 2, [(2, 1), (3, 1), (7, 1), (43, 1), (503, 1)]),
  (1199603626261, 2, [(2, 2), (3, 1), (5, 1), (13, 1), (1693, 1), (908419, 1)]),
  (250158321771508992342961, 13, [(2, 4), (3, 2), (5, 1), (289630763, 1), (1199603626261, 1)]),
  (134761204018086221441083050623183, 5, [(2, 1), (7, 1), (97, 1), (173, 1), (2293, 1), (250158321771508992342961, 1)]),
  (574190705440260654662529049518520511807197031377627642567819, 2, [(2, 1), (3, 1), (17, 1), (643, 1), (17191834147, 1), (3778834904513, 1), (134761204018086221441083050623183, 1)]),
  (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000902868209000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, 31, [(2, 90), (3, 5), (5, 90), (7, 1), (713313275462461, 1), (143535465285847163651, 1), (574190705440260654662529049518520511807197031377627642567819, 1)])]

set_option maxRecDepth 100000 in
theorem c95_ok : certOk [] c95 = true := by decide +kernel

theorem w95 : OMA.S_oeis_a113576.IsOddPalindromicPrime 95 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000902868209000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c95_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c96 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (11637541, 6, [(2, 2), (3, 3), (5, 1), (23, 1), (937, 1)]),
  (27947, 2, [(2, 1), (89, 1), (157, 1)]),
  (1860517, 6, [(2, 2), (3, 3), (7, 1), (23, 1), (107, 1)]),
  (623950423189, 10, [(2, 2), (3, 1), (27947, 1), (1860517, 1)]),
  (473411, 2, [(2, 1), (5, 1), (7, 1), (6763, 1)]),
  (32191949, 2, [(2, 2), (17, 1), (473411, 1)]),
  (643838981, 2, [(2, 2), (5, 1), (32191949, 1)]),
  (7726067773, 2, [(2, 2), (3, 1), (643838981, 1)]),
  (150207956288643597913, 10, [(2, 3), (3, 3), (29, 1), (1297, 1), (2393, 1), (7726067773, 1)]),
  (582509, 2, [(2, 2), (107, 1), (1361, 1)]),
  (83881297, 7, [(2, 4), (3, 2), (582509, 1)]),
  (48871, 3, [(2, 1), (3, 3), (5, 1), (181, 1)]),
  (1075163, 2, [(2, 1), (11, 1), (48871, 1)]),
  (131169887, 5, [(2, 1), (61, 1), (1075163, 1)]),
  (22005400497806879, 17, [(2, 1), (83881297, 1), (131169887, 1)]),
  (355035131631616185787, 2, [(2, 1), (3, 1), (2689, 1), (22005400497806879, 1)]),
  (23029, 2, [(2, 2), (3, 1), (19, 1), (101, 1)]),
  (102203, 2, [(2, 1), (137, 1), (373, 1)]),
  (20693, 2, [(2, 2), (7, 1), (739, 1)]),
  (41387, 2, [(2, 1), (20693, 1)]),
  (1232753183, 5, [(2, 1), (53, 1), (281, 1), (41387, 1)]),
  (357498423071, 11, [(2, 1), (5, 1), (29, 1), (1232753183, 1)]),
  (1464070879327548536599981, 2, [(2, 2), (3, 1), (5, 1), (29, 1), (23029, 1), (102203, 1), (357498423071, 1)]),
  (17214617406763523334336429089625443838025117056385807945775056904208934362333645899141587951, 7, [(2, 1), (3, 1), (5, 2), (37, 1), (5471, 1), (11637541, 1), (623950423189, 1), (150207956288643597913, 1), (355035131631616185787, 1), (1464070879327548536599981, 1)]),
  (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007187778170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, 13, [(2, 91), (3, 2), (5, 91), (47, 1), (191, 1), (719, 1), (17214617406763523334336429089625443838025117056385807945775056904208934362333645899141587951, 1)])]

set_option maxRecDepth 100000 in
theorem c96_ok : certOk [] c96 = true := by decide +kernel

theorem w96 : OMA.S_oeis_a113576.IsOddPalindromicPrime 96 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007187778170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c96_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c97 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (20129, 3, [(2, 5), (17, 1), (37, 1)]),
  (1469857, 23, [(2, 5), (3, 1), (61, 1), (251, 1)]),
  (332187683, 2, [(2, 1), (113, 1), (1469857, 1)]),
  (1185910028311, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (332187683, 1)]),
  (13965276493390337, 3, [(2, 9), (23, 1), (1185910028311, 1)]),
  (10321, 7, [(2, 4), (3, 1), (5, 1), (43, 1)]),
  (13933, 2, [(2, 2), (3, 4), (43, 1)]),
  (15934003, 5, [(2, 1), (3, 1), (7, 1), (73, 1), (5197, 1)]),
  (6264634831480183, 3, [(2, 1), (3, 1), (4703, 1), (13933, 1), (15934003, 1)]),
  (68443, 5, [(2, 1), (3, 1), (11, 1), (17, 1), (61, 1)]),
  (4791011, 2, [(2, 1), (5, 1), (7, 1), (68443, 1)]),
  (12473, 3, [(2, 3), (1559, 1)]),
  (3018467, 2, [(2, 1), (11, 2), (12473, 1)]),
  (18110803, 5, [(2, 1), (3, 1), (3018467, 1)]),
  (10504265741, 2, [(2, 2), (5, 1), (29, 1), (18110803, 1)]),
  (5672134557123334451637419, 2, [(2, 1), (101, 1), (577, 1), (967, 1), (4791011, 1), (10504265741, 1)]),
  (487607, 5, [(2, 1), (7, 1), (29, 1), (1201, 1)]),
  (10739, 6, [(2, 1), (7, 1), (13, 1), (59, 1)]),
  (730253, 2, [(2, 2), (17, 1), (10739, 1)]),
  (284083, 3, [(2, 1), (3, 1), (113, 1), (419, 1)]),
  (2695947671, 7, [(2, 1), (5, 1), (13, 1), (73, 1), (284083, 1)]),
  (48527058079, 3, [(2, 1), (3, 2), (2695947671, 1)]),
  (31468082412107220457, 10, [(2, 3), (3, 1), (37, 1), (730253, 1), (48527058079, 1)]),
  (9447029174280314597409341336321, 3, [(2, 8), (5, 1), (13, 1), (37, 1), (487607, 1), (31468082412107220457, 1)]),
  (2512909760358563682910884795461387, 2, [(2, 1), (7, 1), (19, 1), (9447029174280314597409341336321, 1)]),
  (3686387189783829187515611611801552430102353647300563450881856271614848977350717, 2, [(2, 2), (10321, 1), (6264634831480183, 1), (5672134557123334451637419, 1), (2512909760358563682910884795461387, 1)]),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005606815186065000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, 3, [(2, 90), (5, 91), (193, 1), (20129, 1), (13965276493390337, 1), (3686387189783829187515611611801552430102353647300563450881856271614848977350717, 1)])]

set_option maxRecDepth 100000 in
theorem c97_ok : certOk [] c97 = true := by decide +kernel

theorem w97 : OMA.S_oeis_a113576.IsOddPalindromicPrime 97 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005606815186065000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c97_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c98 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (31543, 3, [(2, 1), (3, 1), (7, 1), (751, 1)]),
  (26249, 3, [(2, 3), (17, 1), (193, 1)]),
  (524981, 2, [(2, 2), (5, 1), (26249, 1)]),
  (1049963, 2, [(2, 1), (524981, 1)]),
  (75597337, 5, [(2, 3), (3, 2), (1049963, 1)]),
  (17011, 2, [(2, 1), (3, 5), (5, 1), (7, 1)]),
  (455192240777, 5, [(2, 3), (7, 1), (13, 1), (277, 1), (409, 1), (5519, 1)]),
  (11834998260203, 2, [(2, 1), (13, 1), (455192240777, 1)]),
  (23669996520407, 5, [(2, 1), (11834998260203, 1)]),
  (119184491999358469193, 3, [(2, 3), (37, 1), (17011, 1), (23669996520407, 1)]),
  (35533, 2, [(2, 2), (3, 3), (7, 1), (47, 1)]),
  (88261626823, 3, [(2, 1), (3, 1), (173, 1), (2393, 1), (35533, 1)]),
  (478483, 3, [(2, 1), (3, 1), (17, 1), (4691, 1)]),
  (2870899, 10, [(2, 1), (3, 1), (478483, 1)]),
  (42967, 3, [(2, 1), (3, 2), (7, 1), (11, 1), (31, 1)]),
  (1203077, 2, [(2, 2), (7, 1), (42967, 1)]),
  (17172721099, 2, [(2, 1), (3, 2), (13, 1), (61, 1), (1203077, 1)]),
  (11130083, 2, [(2, 1), (1607, 1), (3463, 1)]),
  (333891409, 13, [(2, 4), (3, 1), (19, 1), (269, 1), (1361, 1)]),
  (6779111330037970520143, 3, [(2, 1), (3, 1), (7, 1), (13, 2), (257, 1), (11130083, 1), (333891409, 1)]),
  (14221029933036413493981421397, 2, [(2, 2), (367, 1), (1429, 1), (6779111330037970520143, 1)]),
  (487974716924283671775617654833131991872369468313, 5, [(2, 3), (3, 1), (29, 1), (2870899, 1), (17172721099, 1), (14221029933036413493981421397, 1)]),
  (77111701886687185130749772122199499359819708536262500009143487997, 2, [(2, 2), (7, 1), (11, 1), (5813, 1), (88261626823, 1), (487974716924283671775617654833131991872369468313, 1)]),
  (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000397141793000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, 17, [(2, 93), (3, 3), (5, 93), (13, 2), (31543, 1), (75597337, 1), (119184491999358469193, 1), (77111701886687185130749772122199499359819708536262500009143487997, 1)])]

set_option maxRecDepth 100000 in
theorem c98_ok : certOk [] c98 = true := by decide +kernel

theorem w98 : OMA.S_oeis_a113576.IsOddPalindromicPrime 98 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000397141793000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c98_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c99 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (65701, 6, [(2, 2), (3, 2), (5, 2), (73, 1)]),
  (127534661, 3, [(2, 2), (5, 1), (11, 1), (281, 1), (2063, 1)]),
  (22409, 3, [(2, 3), (2801, 1)]),
  (9011958623, 5, [(2, 1), (233, 1), (863, 1), (22409, 1)]),
  (33001792477427, 2, [(2, 1), (1831, 1), (9011958623, 1)]),
  (358901, 2, [(2, 2), (5, 2), (37, 1), (97, 1)]),
  (717803, 2, [(2, 1), (358901, 1)]),
  (926707, 3, [(2, 1), (3, 1), (11, 1), (19, 1), (739, 1)]),
  (2913545623477981, 2, [(2, 2), (3, 1), (5, 1), (73, 1), (717803, 1), (926707, 1)]),
  (20411, 6, [(2, 1), (5, 1), (13, 1), (157, 1)]),
  (31278240295649, 3, [(2, 5), (31, 1), (1009, 1), (1531, 1), (20411, 1)]),
  (1719559544819425649377, 5, [(2, 5), (3, 1), (379, 1), (1511, 1), (31278240295649, 1)]),
  (26863, 5, [(2, 1), (3, 1), (11, 2), (37, 1)]),
  (37409, 3, [(2, 5), (7, 1), (167, 1)]),
  (10885033, 5, [(2, 3), (3, 2), (17, 1), (8893, 1)]),
  (18990172254235601, 7, [(2, 4), (5, 2), (11, 1), (43, 1), (9221, 1), (10885033, 1)]),
  (43396027480162006350974761759, 3, [(2, 1), (3, 1), (379, 1), (26863, 1), (37409, 1), (18990172254235601, 1)]),
  (28593084311700083761529952833717502412749619688078419389119241653748463, 6, [(2, 1), (3, 1), (23, 1), (953, 1), (2913545623477981, 1), (1719559544819425649377, 1), (43396027480162006350974761759, 1)]),
  (10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004190409140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, 11, [(2, 95), (3, 1), (5, 94), (107, 1), (197, 1), (65701, 1), (127534661, 1), (33001792477427, 1), (28593084311700083761529952833717502412749619688078419389119241653748463, 1)])]

set_option maxRecDepth 100000 in
theorem c99_ok : certOk [] c99 = true := by decide +kernel

theorem w99 : OMA.S_oeis_a113576.IsOddPalindromicPrime 99 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004190409140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c99_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

def c100 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (61961, 3, [(2, 3), (5, 1), (1549, 1)]),
  (83911, 3, [(2, 1), (3, 1), (5, 1), (2797, 1)]),
  (1415473777, 10, [(2, 4), (3, 2), (37, 1), (149, 1), (1783, 1)]),
  (45863, 10, [(2, 1), (23, 1), (997, 1)]),
  (17041, 7, [(2, 4), (3, 1), (5, 1), (71, 1)]),
  (6305171, 2, [(2, 1), (5, 1), (37, 1), (17041, 1)]),
  (75993887503, 5, [(2, 1), (3, 4), (13, 1), (53, 1), (269, 1), (2531, 1)]),
  (303975550013, 2, [(2, 2), (75993887503, 1)]),
  (44417, 3, [(2, 7), (347, 1)]),
  (210206739359, 7, [(2, 1), (7, 1), (11, 1), (79, 1), (389, 1), (44417, 1)]),
  (19339020021029, 2, [(2, 2), (23, 1), (210206739359, 1)]),
  (247371980355789088861, 6, [(2, 2), (3, 2), (5, 1), (179, 1), (397, 1), (19339020021029, 1)]),
  (126961, 17, [(2, 4), (3, 1), (5, 1), (23, 2)]),
  (60485570757197, 2, [(2, 2), (13, 1), (19, 1), (383, 1), (1259, 1), (126961, 1)]),
  (82279, 6, [(2, 1), (3, 2), (7, 1), (653, 1)]),
  (94785409, 7, [(2, 7), (3, 2), (82279, 1)]),
  (682913137467107, 5, [(2, 1), (7, 1), (13, 1), (31, 1), (1277, 1), (94785409, 1)]),
  (7330389617571926539, 2, [(2, 1), (3, 1), (1789, 1), (682913137467107, 1)]),
  (886765599782938039932304579102367, 5, [(2, 1), (60485570757197, 1), (7330389617571926539, 1)]),
  (7520070843690489360769039681808416869292950873228368531742974453540014362603571, 2, [(2, 1), (3, 1), (5, 1), (13, 1), (45863, 1), (6305171, 1), (303975550013, 1), (247371980355789088861, 1), (886765599782938039932304579102367, 1)]),
  (1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044665664400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001, 6, [(2, 97), (5, 95), (199, 1), (227, 1), (61961, 1), (83911, 1), (1415473777, 1), (7520070843690489360769039681808416869292950873228368531742974453540014362603571, 1)])]

set_option maxRecDepth 100000 in
theorem c100_ok : certOk [] c100 = true := by decide +kernel

theorem w100 : OMA.S_oeis_a113576.IsOddPalindromicPrime 100 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044665664400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 :=
  ⟨certPrime c100_ok (by decide +kernel), chk_spec (by decide +kernel)⟩

end OMA.A113576H1

theorem OMA.solution : OMA.R_oeis_a113576_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨_, OMA.A113576H1.w1⟩
  · exact ⟨_, OMA.A113576H1.w2⟩
  · exact ⟨_, OMA.A113576H1.w3⟩
  · exact ⟨_, OMA.A113576H1.w4⟩
  · exact ⟨_, OMA.A113576H1.w5⟩
  · exact ⟨_, OMA.A113576H1.w6⟩
  · exact ⟨_, OMA.A113576H1.w7⟩
  · exact ⟨_, OMA.A113576H1.w8⟩
  · exact ⟨_, OMA.A113576H1.w9⟩
  · exact ⟨_, OMA.A113576H1.w10⟩
  · exact ⟨_, OMA.A113576H1.w11⟩
  · exact ⟨_, OMA.A113576H1.w12⟩
  · exact ⟨_, OMA.A113576H1.w13⟩
  · exact ⟨_, OMA.A113576H1.w14⟩
  · exact ⟨_, OMA.A113576H1.w15⟩
  · exact ⟨_, OMA.A113576H1.w16⟩
  · exact ⟨_, OMA.A113576H1.w17⟩
  · exact ⟨_, OMA.A113576H1.w18⟩
  · exact ⟨_, OMA.A113576H1.w19⟩
  · exact ⟨_, OMA.A113576H1.w20⟩
  · exact ⟨_, OMA.A113576H1.w21⟩
  · exact ⟨_, OMA.A113576H1.w22⟩
  · exact ⟨_, OMA.A113576H1.w23⟩
  · exact ⟨_, OMA.A113576H1.w24⟩
  · exact ⟨_, OMA.A113576H1.w25⟩
  · exact ⟨_, OMA.A113576H1.w26⟩
  · exact ⟨_, OMA.A113576H1.w27⟩
  · exact ⟨_, OMA.A113576H1.w28⟩
  · exact ⟨_, OMA.A113576H1.w29⟩
  · exact ⟨_, OMA.A113576H1.w30⟩
  · exact ⟨_, OMA.A113576H1.w31⟩
  · exact ⟨_, OMA.A113576H1.w32⟩
  · exact ⟨_, OMA.A113576H1.w33⟩
  · exact ⟨_, OMA.A113576H1.w34⟩
  · exact ⟨_, OMA.A113576H1.w35⟩
  · exact ⟨_, OMA.A113576H1.w36⟩
  · exact ⟨_, OMA.A113576H1.w37⟩
  · exact ⟨_, OMA.A113576H1.w38⟩
  · exact ⟨_, OMA.A113576H1.w39⟩
  · exact ⟨_, OMA.A113576H1.w40⟩
  · exact ⟨_, OMA.A113576H1.w41⟩
  · exact ⟨_, OMA.A113576H1.w42⟩
  · exact ⟨_, OMA.A113576H1.w43⟩
  · exact ⟨_, OMA.A113576H1.w44⟩
  · exact ⟨_, OMA.A113576H1.w45⟩
  · exact ⟨_, OMA.A113576H1.w46⟩
  · exact ⟨_, OMA.A113576H1.w47⟩
  · exact ⟨_, OMA.A113576H1.w48⟩
  · exact ⟨_, OMA.A113576H1.w49⟩
  · exact ⟨_, OMA.A113576H1.w50⟩
  · exact ⟨_, OMA.A113576H1.w51⟩
  · exact ⟨_, OMA.A113576H1.w52⟩
  · exact ⟨_, OMA.A113576H1.w53⟩
  · exact ⟨_, OMA.A113576H1.w54⟩
  · exact ⟨_, OMA.A113576H1.w55⟩
  · exact ⟨_, OMA.A113576H1.w56⟩
  · exact ⟨_, OMA.A113576H1.w57⟩
  · exact ⟨_, OMA.A113576H1.w58⟩
  · exact ⟨_, OMA.A113576H1.w59⟩
  · exact ⟨_, OMA.A113576H1.w60⟩
  · exact ⟨_, OMA.A113576H1.w61⟩
  · exact ⟨_, OMA.A113576H1.w62⟩
  · exact ⟨_, OMA.A113576H1.w63⟩
  · exact ⟨_, OMA.A113576H1.w64⟩
  · exact ⟨_, OMA.A113576H1.w65⟩
  · exact ⟨_, OMA.A113576H1.w66⟩
  · exact ⟨_, OMA.A113576H1.w67⟩
  · exact ⟨_, OMA.A113576H1.w68⟩
  · exact ⟨_, OMA.A113576H1.w69⟩
  · exact ⟨_, OMA.A113576H1.w70⟩
  · exact ⟨_, OMA.A113576H1.w71⟩
  · exact ⟨_, OMA.A113576H1.w72⟩
  · exact ⟨_, OMA.A113576H1.w73⟩
  · exact ⟨_, OMA.A113576H1.w74⟩
  · exact ⟨_, OMA.A113576H1.w75⟩
  · exact ⟨_, OMA.A113576H1.w76⟩
  · exact ⟨_, OMA.A113576H1.w77⟩
  · exact ⟨_, OMA.A113576H1.w78⟩
  · exact ⟨_, OMA.A113576H1.w79⟩
  · exact ⟨_, OMA.A113576H1.w80⟩
  · exact ⟨_, OMA.A113576H1.w81⟩
  · exact ⟨_, OMA.A113576H1.w82⟩
  · exact ⟨_, OMA.A113576H1.w83⟩
  · exact ⟨_, OMA.A113576H1.w84⟩
  · exact ⟨_, OMA.A113576H1.w85⟩
  · exact ⟨_, OMA.A113576H1.w86⟩
  · exact ⟨_, OMA.A113576H1.w87⟩
  · exact ⟨_, OMA.A113576H1.w88⟩
  · exact ⟨_, OMA.A113576H1.w89⟩
  · exact ⟨_, OMA.A113576H1.w90⟩
  · exact ⟨_, OMA.A113576H1.w91⟩
  · exact ⟨_, OMA.A113576H1.w92⟩
  · exact ⟨_, OMA.A113576H1.w93⟩
  · exact ⟨_, OMA.A113576H1.w94⟩
  · exact ⟨_, OMA.A113576H1.w95⟩
  · exact ⟨_, OMA.A113576H1.w96⟩
  · exact ⟨_, OMA.A113576H1.w97⟩
  · exact ⟨_, OMA.A113576H1.w98⟩
  · exact ⟨_, OMA.A113576H1.w99⟩
  · exact ⟨_, OMA.A113576H1.w100⟩
