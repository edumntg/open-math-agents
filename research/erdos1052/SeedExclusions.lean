import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

open scoped BigOperators

namespace Erdos1052SeedExclusions

/-- The prime-power product identity and evenness of a positive unitary perfect number. -/
structure UnitaryBalance (n : ℕ) : Prop where
  nonzero : n ≠ 0
  even : 2 ∣ n
  product_eq : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

private theorem odd_power_divisibility {b d a : ℕ} (hr : a % (2 * d) = d) :
    1 + b ^ d ∣ 1 + b ^ a := by
  have hdecomp : a = d * (2 * (a / (2 * d)) + 1) := by
    have h := Nat.div_add_mod a (2 * d)
    rw [hr] at h
    linear_combination -h
  rw [hdecomp, pow_mul]
  simpa [add_comm] using
    (Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 ⟨a / (2 * d), rfl⟩)

def SoleRepeatedOddPrime (n : ℕ) : Prop :=
  ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3

variable {n : ℕ}

private theorem source_dvd (h : UnitaryBalance n) {p q : ℕ}
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∈ n.primeFactors := by
  have hprod : q ∣ 2 * n := by
    rw [← h.product_eq]
    exact hd.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp)
  have hcop := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact Nat.mem_primeFactors.mpr ⟨hq, hcop.dvd_of_dvd_mul_left hprod, h.nonzero⟩

private theorem simple_odd_factor (hs : SoleRepeatedOddPrime n) (hn : n ≠ 0)
    {p : ℕ} (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    n.factorization p = 1 := by
  have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
    (Nat.dvd_of_mem_primeFactors hp)
  by_contra h
  have hv : 2 ≤ n.factorization p := by omega
  have hprime := Nat.prime_of_mem_primeFactors hp
  exact hp3 ((hs p).mp ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn).mpr hv⟩)

private theorem no_second_five_source (h : UnitaryBalance n)
    (hs : SoleRepeatedOddPrime n) (hn : n ≠ 0) (he : n.factorization 3 % 4 = 2)
    {p : ℕ} (hp : p ∈ n.primeFactors) (hp3 : p ≠ 3) :
    ¬ 5 ∣ 1 + p ^ n.factorization p := by
  intro hp5
  have h3pow := ((hs 3).mpr rfl).2.2
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, (show 3 ∣ 3 ^ 2 by decide).trans h3pow, hn⟩
  have hfive : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 by decide).trans (odd_power_divisibility he)
  have hsq : 5 ^ 2 ∣ 2 * n := by
    rw [← h.product_eq, ← Finset.mul_prod_erase _ _ hp,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hp3.symm, h3⟩), ← mul_assoc, sq]
    exact Dvd.dvd.mul_right (mul_dvd_mul hp5 hfive) _
  have h5pow := (show Nat.Coprime (5 ^ 2) 2 by decide).dvd_of_dvd_mul_left hsq
  have hbad : (5 : ℕ) = 3 := (hs 5).mp ⟨Nat.prime_five, by decide, h5pow⟩
  omega

/-- An odd prime other than 3 that supplies a second factor of 5 cannot divide n. -/
theorem absent_of_five_dvd_succ (h : UnitaryBalance n)
    (hs : SoleRepeatedOddPrime n) (hn : n ≠ 0) (he : n.factorization 3 % 4 = 2)
    {p : ℕ} (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hd : 5 ∣ p + 1) :
    p ∉ n.primeFactors := by
  intro hp
  apply no_second_five_source h hs hn he hp hp3
  simpa [simple_odd_factor hs hn hp hp2 hp3, add_comm] using hd

/-- Absence propagates backwards along divisibility of an ordinary prime's successor. -/
theorem absent_of_dvd_succ_of_absent (h : UnitaryBalance n)
    (hs : SoleRepeatedOddPrime n) (hn : n ≠ 0)
    {p q : ℕ} (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ p + 1) (habsent : q ∉ n.primeFactors) : p ∉ n.primeFactors := by
  intro hp
  apply habsent
  have hsource : q ∣ 1 + p ^ n.factorization p := by
    simpa [simple_odd_factor hs hn hp hp2 hp3, add_comm] using hd
  exact source_dvd h hp hq hq2 hsource

private theorem avoid_seed_residue (h : UnitaryBalance n) (hn : n ≠ 0)
    {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2 ^ d + 1)
    (habsent : p ∉ n.primeFactors) : padicValNat 2 n % (2 * d) ≠ d := by
  intro hr
  apply habsent
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, h.even, hn⟩
  have hsource : p ∣ 1 + 2 ^ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact (show p ∣ 1 + 2 ^ d by simpa [add_comm] using hd).trans
      (odd_power_divisibility hr)
  exact source_dvd h h2 hp hp2 hsource

private theorem avoid_direct (h : UnitaryBalance n)
    (hs : SoleRepeatedOddPrime n) (hn : n ≠ 0) (he : n.factorization 3 % 4 = 2)
    {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hd : p ∣ 2 ^ d + 1) (hfive : 5 ∣ p + 1) : padicValNat 2 n % (2 * d) ≠ d :=
  avoid_seed_residue h hn hp hp2 hd (absent_of_five_dvd_succ h hs hn he hp2 hp3 hfive)

/-- Additional residue classes excluded by the unique source of 5. -/
theorem extra_exclusions (h : UnitaryBalance n)
    (hs : SoleRepeatedOddPrime n) (he : n.factorization 3 % 4 = 2) :
    ∀ d ∈ ({227, 263, 271, 283, 293, 311, 337, 367, 397, 509} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d := by
  have hn := h.nonzero
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply avoid_seed_residue h hn (p := 297371) (by norm_num) (by decide) (by decide)
    apply absent_of_dvd_succ_of_absent h hs hn (q := 24781) (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    apply absent_of_dvd_succ_of_absent h hs hn (q := 12391) (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    apply absent_of_dvd_succ_of_absent h hs hn (q := 1549) (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact absent_of_five_dvd_succ h hs hn he (by decide) (by decide) (by decide)
  · exact avoid_direct h hs hn he (p := 1579) (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · apply avoid_seed_residue h hn (p := 1627) (by norm_num) (by decide) (by decide)
    apply absent_of_dvd_succ_of_absent h hs hn (q := 37) (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    apply absent_of_dvd_succ_of_absent h hs hn (q := 19) (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact absent_of_five_dvd_succ h hs hn he (by decide) (by decide) (by decide)
  · exact avoid_direct h hs hn he (p := 1699) (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · apply avoid_seed_residue h hn (p := 26371) (by norm_num) (by decide) (by decide)
    apply absent_of_dvd_succ_of_absent h hs hn (q := 19) (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact absent_of_five_dvd_succ h hs hn he (by decide) (by decide) (by decide)
  · apply avoid_seed_residue h hn (p := 64067) (by norm_num) (by decide) (by decide)
    apply absent_of_dvd_succ_of_absent h hs hn (q := 19) (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact absent_of_five_dvd_succ h hs hn he (by decide) (by decide) (by decide)
  · exact avoid_direct h hs hn he (p := 21569) (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · apply avoid_seed_residue h hn (p := 2203) (by norm_num) (by decide) (by decide)
    apply absent_of_dvd_succ_of_absent h hs hn (q := 19) (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact absent_of_five_dvd_succ h hs hn he (by decide) (by decide) (by decide)
  · exact avoid_direct h hs hn he (p := 13499) (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · exact avoid_direct h hs hn he (p := 1019) (by norm_num) (by decide) (by decide)
      (by decide) (by decide)

end Erdos1052SeedExclusions
