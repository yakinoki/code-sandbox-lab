module

public import Mathlib

namespace TestCodes.ConsecutiveProducts

def risingProduct3 (n : ℕ) : ℕ := n * (n + 1) * (n + 2)

def fallingProduct5 (n : ℕ) : ℕ := n * (n - 1) * (n - 2) * (n - 3) * (n - 4)

def fallingProduct6 (n : ℕ) : ℕ :=
  n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5)

def risingProduct4 (n : ℕ) : ℕ := n * (n + 1) * (n + 2) * (n + 3)

def risingProduct5 (n : ℕ) : ℕ := n * (n + 1) * (n + 2) * (n + 3) * (n + 4)

def IsCube (m : ℕ) : Prop := ∃ x : ℕ, m = x ^ 3
def IsKthPower (m k : ℕ) : Prop := ∃ x : ℕ, m = x ^ k

def kFreePart (n k : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p % k)

def kRootPart (n k : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p / k)

def descendingProduct (n k : ℕ) : ℕ :=
  ∏ i ∈ Finset.range k, (n - i)

theorem fallingProduct5_eq_descendingProduct (n : ℕ) :
    fallingProduct5 n = descendingProduct n 5 := by
  simp [fallingProduct5, descendingProduct, Finset.prod_range_succ]

theorem fallingProduct6_eq_descendingProduct (n : ℕ) :
    fallingProduct6 n = descendingProduct n 6 := by
  simp [fallingProduct6, descendingProduct, Finset.prod_range_succ]

theorem risingProduct4_eq_descendingProduct (n : ℕ) :
    risingProduct4 n = descendingProduct (n + 3) 4 := by
  simp [risingProduct4, descendingProduct, Finset.prod_range_succ]
  ring

theorem risingProduct5_eq_descendingProduct (n : ℕ) :
    risingProduct5 n = descendingProduct (n + 4) 5 := by
  simp [risingProduct5, descendingProduct, Finset.prod_range_succ]
  ring

theorem eq_kFreePart_mul_kRootPart_pow {n k : ℕ} (hn : n ≠ 0) :
    n = kFreePart n k * kRootPart n k ^ k := by
  calc
    n = n.factorization.prod (fun p e => p ^ e) :=
      (Nat.prod_factorization_pow_eq_self hn).symm
    _ = kFreePart n k * kRootPart n k ^ k := by
      rw [Nat.prod_factorization_eq_prod_primeFactors]
      dsimp [kFreePart, kRootPart]
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      rw [← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      simpa [Nat.mul_comm] using (Nat.mod_add_div (n.factorization p) k).symm

theorem factorization_descendingProduct {n k p : ℕ} (hn : k ≤ n) :
    (descendingProduct n k).factorization p =
      ∑ i ∈ Finset.range k, (n - i).factorization p := by
  unfold descendingProduct
  apply Nat.factorization_prod_apply
  intro i hi
  have hik : i < k := Finset.mem_range.mp hi
  omega

theorem no_two_large_prime_divisors {n k p i j : ℕ} (hn : k ≤ n)
    (hpk : k ≤ p) (hi : i < k) (hj : j < k) (hij : i ≠ j)
    (hip : p ∣ n - i) (hjp : p ∣ n - j) : False := by
  rcases lt_or_gt_of_ne hij with h | h
  · have hdiv : p ∣ (n - i) - (n - j) := Nat.dvd_sub hip hjp
    have heq : (n - i) - (n - j) = j - i := by omega
    rw [heq] at hdiv
    have hpos : 0 < j - i := by omega
    have hple : p ≤ j - i := Nat.le_of_dvd hpos hdiv
    omega
  · have hdiv : p ∣ (n - j) - (n - i) := Nat.dvd_sub hjp hip
    have heq : (n - j) - (n - i) = i - j := by omega
    rw [heq] at hdiv
    have hpos : 0 < i - j := by omega
    have hple : p ≤ i - j := Nat.le_of_dvd hpos hdiv
    omega

theorem isKthPower_iff_factorization_mod_eq_zero {n k : ℕ} (hk : 0 < k) :
    IsKthPower n k ↔ ∀ p : ℕ, p.Prime → n.factorization p % k = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ p hp
    rw [Nat.factorization_pow]
    simp
  · intro h
    by_cases hn : n = 0
    · exact ⟨0, by simp [hn, hk.ne']⟩
    · have hfree : kFreePart n k = 1 := by
        unfold kFreePart
        rw [Finset.prod_eq_one]
        intro p hp
        have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
        rw [h p hprime]
        simp
      refine ⟨kRootPart n k, ?_⟩
      calc
        n = kFreePart n k * kRootPart n k ^ k :=
          eq_kFreePart_mul_kRootPart_pow hn
        _ = kRootPart n k ^ k := by simp [hfree]

theorem factorization_kFreePart {n k p : ℕ} (hp : p.Prime) :
    (kFreePart n k).factorization p = n.factorization p % k := by
  classical
  unfold kFreePart
  rw [Nat.factorization_prod_apply (p := p) (S := n.primeFactors)
    (g := fun q => q ^ (n.factorization q % k))
    (fun q hq => pow_ne_zero _ (Nat.pos_of_mem_primeFactors hq).ne')]
  by_cases hmem : p ∈ n.primeFactors
  · rw [Finset.sum_eq_single p]
    · simp [Nat.factorization_pow, hp.factorization]
    · intro q hq hqp
      simp [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors hq).factorization, hqp]
    · intro hnot
      exact (hnot hmem).elim
  · have hsum : (∑ q ∈ n.primeFactors,
        (q ^ (n.factorization q % k)).factorization p) = 0 := by
      apply Finset.sum_eq_zero
      intro q hq
      have hqp : q ≠ p := by
        intro heq
        exact hmem (heq ▸ hq)
      simp [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors hq).factorization, hqp]
    rw [hsum]
    have hfact : n.factorization p = 0 := by
      by_cases hn : n = 0
      · simp [hn]
      · apply Nat.factorization_eq_zero_of_not_dvd
        intro hdiv
        exact hmem ((Nat.mem_primeFactors_of_ne_zero hn).mpr ⟨hp, hdiv⟩)
    simp [hfact]

theorem factorization_mod_eq_zero_of_unique_term {n len e p i : ℕ}
    (hn : len ≤ n) (he : 0 < e) (hp : p.Prime) (hi : i < len)
    (hpow : IsKthPower (descendingProduct n len) e)
    (hunique : ∀ j < len, j ≠ i → ¬ p ∣ n - j) :
    (n - i).factorization p % e = 0 := by
  have htotal := (isKthPower_iff_factorization_mod_eq_zero he).mp hpow p hp
  rw [factorization_descendingProduct hn] at htotal
  have hsum : (∑ j ∈ Finset.range len, (n - j).factorization p) =
      (n - i).factorization p := by
    apply Finset.sum_eq_single i
    · intro j hj hji
      have hnot : ¬ p ∣ n - j := hunique j (Finset.mem_range.mp hj) hji
      simp [Nat.factorization_eq_zero_of_not_dvd hnot]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hi)).elim
  rw [hsum] at htotal
  exact htotal

theorem factorization_mod_eq_zero_of_large_prime {n len e p i : ℕ}
    (hn : len ≤ n) (he : 0 < e) (hp : p.Prime) (hi : i < len)
    (hpow : IsKthPower (descendingProduct n len) e) (hplen : len ≤ p) :
    (n - i).factorization p % e = 0 := by
  by_cases hdiv : p ∣ n - i
  · apply factorization_mod_eq_zero_of_unique_term hn he hp hi hpow
    intro j hj hji hdivj
    exact no_two_large_prime_divisors hn hplen hi hj hji.symm hdiv hdivj
  · simp [Nat.factorization_eq_zero_of_not_dvd hdiv]

theorem factorization_six :
    (6 : ℕ).factorization = Finsupp.single 2 1 + Finsupp.single 3 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    Nat.factorization_mul (by norm_num) (by norm_num),
    (by norm_num : Nat.Prime 2).factorization,
    (by norm_num : Nat.Prime 3).factorization]

theorem squareFreePart_dvd_six_of_fiveSquare {n i : ℕ} (hn : 5 ≤ n)
    (hi : i < 5) (hsq : IsKthPower (descendingProduct n 5) 2) :
    kFreePart (n - i) 2 ∣ 6 := by
  have hfreePos : 0 < kFreePart (n - i) 2 := by
    unfold kFreePart
    exact Finset.prod_pos fun p hp =>
      Nat.pow_pos (Nat.pos_of_mem_primeFactors hp)
  have hfact : (kFreePart (n - i) 2).factorization ≤ (6 : ℕ).factorization := by
    intro p
    by_cases hp : p.Prime
    · by_cases h2 : p = 2
      · subst p
        rw [factorization_kFreePart hp]
        have hmod : (n - i).factorization 2 % 2 < 2 :=
          Nat.mod_lt _ (by decide)
        have hval : (6 : ℕ).factorization 2 = 1 := by rw [factorization_six]; simp
        rw [hval]
        omega
      · by_cases h3 : p = 3
        · subst p
          rw [factorization_kFreePart hp]
          have hmod : (n - i).factorization 3 % 2 < 2 :=
            Nat.mod_lt _ (by decide)
          have hval : (6 : ℕ).factorization 3 = 1 := by rw [factorization_six]; simp
          rw [hval]
          omega
        · have hpk : 5 ≤ p := by
            by_contra hlt
            have hlt : p < 5 := Nat.lt_of_not_ge hlt
            interval_cases p <;> norm_num at *
          have hres := factorization_mod_eq_zero_of_large_prime
            hn (by decide : 0 < 2) hp hi hsq hpk
          rw [factorization_kFreePart hp, hres]
          have hnot : ¬ p ∣ 6 := by
            intro hdiv
            have hple : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdiv
            have hrange : p = 5 ∨ p = 6 := by omega
            rcases hrange with rfl | rfl
            · norm_num at hdiv
            · norm_num at hp
          simp [Nat.factorization_eq_zero_of_not_dvd hnot]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact (Nat.factorization_le_iff_dvd hfreePos.ne' (by norm_num : (6 : ℕ) ≠ 0)).mp hfact

theorem divisor_six_options {a : ℕ} (h : a ∣ 6) :
    a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 6 := by
  have ha : a ≤ 6 := Nat.le_of_dvd (by norm_num) h
  interval_cases a <;> norm_num at h <;> norm_num

theorem squareFreeParts_ne_of_lt {n i j : ℕ} (hn : 5 ≤ n) (hi : i < 5) (hj : j < 5)
    (hij : i < j) (hsq : IsKthPower (descendingProduct n 5) 2) :
    kFreePart (n - i) 2 ≠ kFreePart (n - j) 2 := by
  intro heq
  set a := kFreePart (n - i) 2
  set xi := kRootPart (n - i) 2
  set xj := kRootPart (n - j) 2
  have haPos : 0 < a := by
    dsimp [a, kFreePart]
    exact Finset.prod_pos fun p hp =>
      Nat.pow_pos (Nat.pos_of_mem_primeFactors hp)
  have hxjPos : 0 < xj := by
    dsimp [xj, kRootPart]
    exact Finset.prod_pos fun p hp =>
      Nat.pow_pos (Nat.pos_of_mem_primeFactors hp)
  have hdi : n - i = a * xi ^ 2 := by
    simpa [a, xi] using eq_kFreePart_mul_kRootPart_pow (by omega : n - i ≠ 0)
  have hdj : n - j = a * xj ^ 2 := by
    simpa [a, xj, heq] using eq_kFreePart_mul_kRootPart_pow (by omega : n - j ≠ 0)
  have hprodOrder : a * xj ^ 2 < a * xi ^ 2 := by
    rw [← hdj, ← hdi]
    omega
  have hpowOrder : xj ^ 2 < xi ^ 2 :=
    (Nat.mul_lt_mul_left haPos).mp hprodOrder
  have hxOrder : xj < xi := by
    by_contra hnot
    have hle : xi ≤ xj := Nat.le_of_not_gt hnot
    have hp : xi ^ 2 ≤ xj ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hdiff : j - i = a * xi ^ 2 - a * xj ^ 2 := by
    calc
      j - i = (n - i) - (n - j) := by omega
      _ = a * xi ^ 2 - a * xj ^ 2 := by rw [hdi, hdj]
  have hdiffPow : j - i = a * (xi ^ 2 - xj ^ 2) := by
    calc
      j - i = a * xi ^ 2 - a * xj ^ 2 := hdiff
      _ = a * (xi ^ 2 - xj ^ 2) := by rw [← Nat.mul_sub_left_distrib]
  have hxStep : xj + 1 ≤ xi := by omega
  have hpStep : (xj + 1) ^ 2 ≤ xi ^ 2 := Nat.pow_le_pow_left hxStep 2
  have hgapAdd : xj ^ 2 + 3 ≤ xi ^ 2 := by nlinarith
  have hgap : 3 ≤ xi ^ 2 - xj ^ 2 := by omega
  have hdiffle : j - i ≤ 4 := by omega
  have hgapScaled : 3 * a ≤ a * (xi ^ 2 - xj ^ 2) :=
    by simpa [Nat.mul_comm] using Nat.mul_le_mul_left a hgap
  have hprodBound : a * (xi ^ 2 - xj ^ 2) ≤ 4 := by
    rw [← hdiffPow]
    exact hdiffle
  have haOne : a = 1 := by
    by_contra hne
    omega
  have hgapAddLower : xj ^ 2 + (2 * xj + 1) ≤ xi ^ 2 := by nlinarith
  have hgapLower : 2 * xj + 1 ≤ xi ^ 2 - xj ^ 2 := by omega
  have hgapUpper : xi ^ 2 - xj ^ 2 ≤ 4 := by
    have h := hprodBound
    rw [haOne] at h
    simpa using h
  have hxjOne : xj = 1 := by
    have hxjLe : xj ≤ 1 := by omega
    omega
  have hxiSqUpper : xi ^ 2 ≤ 5 := by
    have h := hgapUpper
    rw [hxjOne] at h
    omega
  have hxiTwo : xi = 2 := by
    by_contra hne
    have hxiThree : 3 ≤ xi := by omega
    have hp : 9 ≤ xi ^ 2 := Nat.pow_le_pow_left hxiThree 2
    omega
  have htermj : n - j = 1 := by rw [hdj, haOne, hxjOne]; norm_num
  have htermi : n - i = 4 := by rw [hdi, haOne, hxiTwo]; norm_num
  have hnFive : n = 5 := by omega
  have hpFive : Nat.Prime 5 := by norm_num
  have hfactorFive : (5 : ℕ).factorization 5 = 1 := by
    rw [hpFive.factorization]
    simp
  have hresFive : (5 : ℕ).factorization 5 % 2 = 0 := by
    have hres := factorization_mod_eq_zero_of_large_prime
      (n := n) (len := 5) (e := 2) (p := 5) (i := 0)
      hn (by decide) hpFive (by decide) hsq (by decide)
    simpa [hnFive] using hres
  rw [hfactorFive] at hresFive
  norm_num at hresFive

theorem fallingProduct5_not_square {n : ℕ} (hn : 5 ≤ n) :
    ¬ IsKthPower (fallingProduct5 n) 2 := by
  intro h
  have hsq : IsKthPower (descendingProduct n 5) 2 := by
    simpa [fallingProduct5_eq_descendingProduct] using h
  let f : Fin 5 → ℕ := fun i => kFreePart (n - (i : ℕ)) 2
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin 5)) := by
    intro i hi j hj heq
    by_cases hlt : (i : ℕ) < j
    · exact False.elim <| squareFreeParts_ne_of_lt hn i.is_lt j.is_lt hlt hsq heq
    · by_cases hgt : (j : ℕ) < i
      · exact False.elim <|
          squareFreeParts_ne_of_lt hn j.is_lt i.is_lt hgt hsq heq.symm
      · exact Fin.ext (by omega)
  let values : Finset ℕ := {1, 2, 3, 6}
  have hsubset : (Finset.univ.image f) ⊆ values := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    have hdiv := squareFreePart_dvd_six_of_fiveSquare hn i.is_lt hsq
    rcases divisor_six_options hdiv with h1 | h2 | h3 | h6
    · simp [values, f, h1]
    · simp [values, f, h2]
    · simp [values, f, h3]
    · simp [values, f, h6]
  have hcard : (Finset.univ.image f).card = 5 := by
    rw [Finset.card_image_iff.mpr hinj]
    simp
  have hle : (Finset.univ.image f).card ≤ values.card :=
    Finset.card_le_card hsubset
  norm_num [values] at hcard hle
  omega

theorem squareFreeParts_ne_of_lt_six {n i j : ℕ} (hn : 6 ≤ n) (hi : i < 6)
    (hj : j < 6) (hij : i < j) (hsq : IsKthPower (descendingProduct n 6) 2) :
    kFreePart (n - i) 2 ≠ kFreePart (n - j) 2 := by
  intro heq
  set a := kFreePart (n - i) 2
  set xi := kRootPart (n - i) 2
  set xj := kRootPart (n - j) 2
  have haPos : 0 < a := by
    dsimp [a, kFreePart]
    exact Finset.prod_pos fun p hp =>
      Nat.pow_pos (Nat.pos_of_mem_primeFactors hp)
  have hxjPos : 0 < xj := by
    dsimp [xj, kRootPart]
    exact Finset.prod_pos fun p hp =>
      Nat.pow_pos (Nat.pos_of_mem_primeFactors hp)
  have hdi : n - i = a * xi ^ 2 := by
    simpa [a, xi] using eq_kFreePart_mul_kRootPart_pow (by omega : n - i ≠ 0)
  have hdj : n - j = a * xj ^ 2 := by
    simpa [a, xj, heq] using eq_kFreePart_mul_kRootPart_pow (by omega : n - j ≠ 0)
  have hprodOrder : a * xj ^ 2 < a * xi ^ 2 := by
    rw [← hdj, ← hdi]
    omega
  have hpowOrder : xj ^ 2 < xi ^ 2 :=
    (Nat.mul_lt_mul_left haPos).mp hprodOrder
  have hxOrder : xj < xi := by
    by_contra hnot
    have hle : xi ≤ xj := Nat.le_of_not_gt hnot
    have hp : xi ^ 2 ≤ xj ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hdiff : j - i = a * xi ^ 2 - a * xj ^ 2 := by
    calc
      j - i = (n - i) - (n - j) := by omega
      _ = a * xi ^ 2 - a * xj ^ 2 := by rw [hdi, hdj]
  have hdiffPow : j - i = a * (xi ^ 2 - xj ^ 2) := by
    calc
      j - i = a * xi ^ 2 - a * xj ^ 2 := hdiff
      _ = a * (xi ^ 2 - xj ^ 2) := by rw [← Nat.mul_sub_left_distrib]
  have hxStep : xj + 1 ≤ xi := by omega
  have hpStep : (xj + 1) ^ 2 ≤ xi ^ 2 := Nat.pow_le_pow_left hxStep 2
  have hgapAdd : xj ^ 2 + 3 ≤ xi ^ 2 := by nlinarith
  have hgap : 3 ≤ xi ^ 2 - xj ^ 2 := by omega
  have hdiffle : j - i ≤ 5 := by omega
  have hgapScaled : 3 * a ≤ a * (xi ^ 2 - xj ^ 2) :=
    by simpa [Nat.mul_comm] using Nat.mul_le_mul_left a hgap
  have hprodBound : a * (xi ^ 2 - xj ^ 2) ≤ 5 := by
    rw [← hdiffPow]
    exact hdiffle
  have haOne : a = 1 := by
    by_contra hne
    omega
  have hgapAddLower : xj ^ 2 + (2 * xj + 1) ≤ xi ^ 2 := by nlinarith
  have hgapLower : 2 * xj + 1 ≤ xi ^ 2 - xj ^ 2 := by omega
  have hgapUpper : xi ^ 2 - xj ^ 2 ≤ 5 := by
    have h := hprodBound
    rw [haOne] at h
    simpa using h
  have hxjBound : xj ≤ 2 := by omega
  by_cases hxjOne : xj = 1
  · have hxiTwo : xi = 2 := by
      by_contra hne
      have hxiThree : 3 ≤ xi := by omega
      have hp : 9 ≤ xi ^ 2 := Nat.pow_le_pow_left hxiThree 2
      have hgapUpper' : xi ^ 2 - 1 ≤ 5 := by simpa [hxjOne] using hgapUpper
      omega
    have htermj : n - j = 1 := by rw [hdj, haOne, hxjOne]; norm_num
    have htermi : n - i = 4 := by rw [hdi, haOne, hxiTwo]; norm_num
    have hnSix : n = 6 := by omega
    have hjFive : j = 5 := by omega
    have hiTwo : i = 2 := by omega
    have hprimeFive : Nat.Prime 5 := by norm_num
    have hunique : ∀ l < 6, l ≠ 1 → ¬ 5 ∣ 6 - l := by
      intro l hl hli hdiv
      have hlow : 5 ≤ 6 - l := Nat.le_of_dvd (by omega) hdiv
      have heq : 6 - l = 5 := by
        by_contra hne
        have hsix : 6 - l = 6 := by omega
        rw [hsix] at hdiv
        norm_num at hdiv
      omega
    have hres := factorization_mod_eq_zero_of_unique_term
      (n := 6) (len := 6) (e := 2) (p := 5) (i := 1)
      (by omega) (by decide) hprimeFive (by decide)
      (by simpa [hnSix] using hsq) hunique
    have hfactFive : (5 : ℕ).factorization 5 = 1 := by
      rw [hprimeFive.factorization]
      simp
    rw [hfactFive] at hres
    norm_num at hres
  · have hxjTwo : xj = 2 := by omega
    have hxiThree : xi = 3 := by
      by_contra hne
      have hxiFour : 4 ≤ xi := by omega
      have hp : 16 ≤ xi ^ 2 := Nat.pow_le_pow_left hxiFour 2
      have hgapUpper' : xi ^ 2 - 4 ≤ 5 := by simpa [hxjTwo] using hgapUpper
      omega
    have htermj : n - j = 4 := by rw [hdj, haOne, hxjTwo]; norm_num
    have htermi : n - i = 9 := by rw [hdi, haOne, hxiThree]; norm_num
    have hnNine : n = 9 := by omega
    have hjFive : j = 5 := by omega
    have hiZero : i = 0 := by omega
    have hprimeSeven : Nat.Prime 7 := by norm_num
    have hres := factorization_mod_eq_zero_of_large_prime
      (n := n) (len := 6) (e := 2) (p := 7) (i := 2)
      hn (by decide) hprimeSeven (by decide) hsq (by omega)
    have hfactSeven : (7 : ℕ).factorization 7 = 1 := by
      rw [hprimeSeven.factorization]
      simp
    have hresSeven : (7 : ℕ).factorization 7 % 2 = 0 := by
      simpa [hnNine] using hres
    rw [hfactSeven] at hresSeven
    norm_num at hresSeven

theorem squareFreePart_dvd_six_of_sixSquare_nonFive {n i : ℕ} (hn : 6 ≤ n)
    (hi : i < 6) (hsq : IsKthPower (descendingProduct n 6) 2)
    (hnot5 : ¬ 5 ∣ n - i) :
    kFreePart (n - i) 2 ∣ 6 := by
  have hfreePos : 0 < kFreePart (n - i) 2 := by
    unfold kFreePart
    exact Finset.prod_pos fun p hp =>
      Nat.pow_pos (Nat.pos_of_mem_primeFactors hp)
  have hfact : (kFreePart (n - i) 2).factorization ≤ (6 : ℕ).factorization := by
    intro p
    by_cases hp : p.Prime
    · by_cases h2 : p = 2
      · subst p
        rw [factorization_kFreePart hp]
        have hmod : (n - i).factorization 2 % 2 < 2 :=
          Nat.mod_lt _ (by decide)
        have hval : (6 : ℕ).factorization 2 = 1 := by rw [factorization_six]; simp
        rw [hval]
        omega
      · by_cases h3 : p = 3
        · subst p
          rw [factorization_kFreePart hp]
          have hmod : (n - i).factorization 3 % 2 < 2 :=
            Nat.mod_lt _ (by decide)
          have hval : (6 : ℕ).factorization 3 = 1 := by rw [factorization_six]; simp
          rw [hval]
          omega
        · by_cases h5 : p = 5
          · subst p
            rw [factorization_kFreePart hp]
            simp [Nat.factorization_eq_zero_of_not_dvd hnot5]
          · have hpk : 6 ≤ p := by
              by_contra hlt
              have hlt : p < 6 := Nat.lt_of_not_ge hlt
              interval_cases p
              · norm_num at hp
              · norm_num at hp
              · exact h2 rfl
              · exact h3 rfl
              · norm_num at hp
              · exact h5 rfl
            have hres := factorization_mod_eq_zero_of_large_prime
              hn (by decide : 0 < 2) hp hi hsq hpk
            rw [factorization_kFreePart hp, hres]
            have hnot : ¬ p ∣ 6 := by
              intro hdiv
              have hple : p ≤ 6 := Nat.le_of_dvd (by norm_num) hdiv
              have hrange : p = 5 ∨ p = 6 := by omega
              rcases hrange with rfl | rfl
              · exact h5 rfl
              · norm_num at hp
            simp [Nat.factorization_eq_zero_of_not_dvd hnot]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact (Nat.factorization_le_iff_dvd hfreePos.ne' (by norm_num : (6 : ℕ) ≠ 0)).mp hfact

theorem fiveDivisor_index {n i r : ℕ} (hn : 6 ≤ n) (hi : i < 6)
    (hr : n % 5 = r) (hdiv : 5 ∣ n - i) :
    i = r ∨ (r = 0 ∧ i = 5) := by
  have hdivMod : (n - i) % 5 = 0 := Nat.mod_eq_zero_of_dvd hdiv
  have hdecomp : n % 5 + 5 * (n / 5) = n := Nat.mod_add_div n 5
  omega

theorem risingProduct3_not_cube {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsCube (risingProduct3 n) := by
  intro h
  rcases h with ⟨x, hx⟩
  have hnpos : 0 < n := by omega
  have hlo : n ^ 3 < risingProduct3 n := by
    dsimp [risingProduct3]
    nlinarith
  have hhi : risingProduct3 n < (n + 1) ^ 3 := by
    dsimp [risingProduct3]
    nlinarith
  have hxn : n < x := by
    by_contra hnot
    have hle : x ≤ n := by omega
    have hp : x ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hle 3
    omega
  have hupper : x < n + 1 := by
    by_contra hnot
    have hle : n + 1 ≤ x := by omega
    have hp : (n + 1) ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hle 3
    omega
  omega

theorem risingProduct4_not_square {n : ℕ} (hn : 1 ≤ n) :
    ¬ ∃ x : ℕ, risingProduct4 n = x ^ 2 := by
  rintro ⟨x, hx⟩
  have hprodPos : 0 < risingProduct4 n := by
    dsimp [risingProduct4]
    positivity
  have hxPos : 0 < x := by
    by_contra h
    have hxZero : x = 0 := Nat.eq_zero_of_not_pos h
    rw [hxZero] at hx
    rw [hx] at hprodPos
    norm_num at hprodPos
  let y := n ^ 2 + 3 * n + 1
  have hidentity : risingProduct4 n + 1 = y ^ 2 := by
    dsimp [y, risingProduct4]
    ring
  have hxLtY : x < y := by
    by_contra h
    have hyLeX : y ≤ x := Nat.le_of_not_gt h
    have hpow := Nat.pow_le_pow_left hyLeX 2
    rw [← hx, ← hidentity] at hpow
    omega
  have hgap : x ^ 2 + 2 * x + 1 ≤ y ^ 2 := by
    have hstep : x + 1 ≤ y := by omega
    have hpow := Nat.pow_le_pow_left hstep 2
    nlinarith
  rw [← hx, ← hidentity] at hgap
  nlinarith

theorem five_nonFive_indices_impossible {n : ℕ}
    (hn : 6 ≤ n) (hsq : IsKthPower (descendingProduct n 6) 2)
    (indices : Fin 5 → ℕ)
    (hbound : ∀ j, indices j < 6)
    (hinj : Function.Injective indices)
    (hnot5 : ∀ j, ¬ 5 ∣ n - indices j) : False := by
  let f : Fin 5 → ℕ := fun j => kFreePart (n - indices j) 2
  have hinjF : Function.Injective f := by
    intro i j heq
    by_contra hne
    have hneVal : indices i ≠ indices j := by
      intro h
      exact hne (hinj h)
    have hlt : indices i < indices j ∨ indices j < indices i :=
      lt_or_gt_of_ne hneVal
    rcases hlt with hlt | hlt
    · exact (squareFreeParts_ne_of_lt_six hn (hbound i) (hbound j) hlt hsq heq).elim
    · exact (squareFreeParts_ne_of_lt_six hn (hbound j) (hbound i) hlt hsq heq.symm).elim
  let values : Finset ℕ := {1, 2, 3, 6}
  have hsubset : (Finset.univ.image f) ⊆ values := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
    have hdiv := squareFreePart_dvd_six_of_sixSquare_nonFive
      hn (hbound j) hsq (hnot5 j)
    rcases divisor_six_options hdiv with h1 | h2 | h3 | h6
    · change kFreePart (n - indices j) 2 ∈ values
      rw [h1]
      simp [values]
    · change kFreePart (n - indices j) 2 ∈ values
      rw [h2]
      simp [values]
    · change kFreePart (n - indices j) 2 ∈ values
      rw [h3]
      simp [values]
    · change kFreePart (n - indices j) 2 ∈ values
      rw [h6]
      simp [values]
  have hcard : (Finset.univ.image f).card = 5 := by
    rw [Finset.card_image_iff.mpr (fun i _ j _ h => hinjF h)]
    simp
  have hle : (Finset.univ.image f).card ≤ values.card :=
    Finset.card_le_card hsubset
  norm_num [values] at hcard hle
  omega

theorem four_interior_freeParts_prod {n : ℕ}
    (hn : 6 ≤ n) (hsq : IsKthPower (descendingProduct n 6) 2)
    (hr : n % 5 = 0) :
    (∏ j : Fin 4, kFreePart (n - ((j : ℕ) + 1)) 2) = 36 := by
  let indices : Fin 4 → ℕ := fun j => (j : ℕ) + 1
  let f : Fin 4 → ℕ := fun j => kFreePart (n - indices j) 2
  have hbound (j : Fin 4) : indices j < 6 := by
    dsimp [indices]
    omega
  have hinjIndices : Function.Injective indices := by
    intro i j h
    apply Fin.ext
    dsimp [indices] at h
    omega
  have hnot5 (j : Fin 4) : ¬ 5 ∣ n - indices j := by
    intro hdiv
    have hcases := fiveDivisor_index hn (hbound j) hr hdiv
    rcases hcases with h | ⟨_, h⟩ <;> dsimp [indices] at h <;> omega
  have hinjF : Function.Injective f := by
    intro i j heq
    by_contra hne
    have hneVal : indices i ≠ indices j := by
      intro heq'
      exact hne (hinjIndices heq')
    rcases lt_or_gt_of_ne hneVal with hlt | hlt
    · exact (squareFreeParts_ne_of_lt_six hn (hbound i) (hbound j) hlt hsq heq).elim
    · exact (squareFreeParts_ne_of_lt_six hn (hbound j) (hbound i) hlt hsq heq.symm).elim
  let values : Finset ℕ := {1, 2, 3, 6}
  have hsubset : (Finset.univ.image f) ⊆ values := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
    have hdiv := squareFreePart_dvd_six_of_sixSquare_nonFive
      hn (hbound j) hsq (hnot5 j)
    rcases divisor_six_options hdiv with h1 | h2 | h3 | h6
    · change kFreePart (n - indices j) 2 ∈ values
      rw [h1]
      simp [values]
    · change kFreePart (n - indices j) 2 ∈ values
      rw [h2]
      simp [values]
    · change kFreePart (n - indices j) 2 ∈ values
      rw [h3]
      simp [values]
    · change kFreePart (n - indices j) 2 ∈ values
      rw [h6]
      simp [values]
  have hcard : (Finset.univ.image f).card = 4 := by
    rw [Finset.card_image_iff.mpr (fun i _ j _ h => hinjF h)]
    simp
  have himage : Finset.univ.image f = values :=
    Finset.eq_of_subset_of_card_le hsubset (by rw [hcard]; norm_num [values])
  calc
    ∏ j : Fin 4, kFreePart (n - ((j : ℕ) + 1)) 2 =
        ∏ j ∈ Finset.univ, f j := by
          simp [f, indices]
    _ = ∏ a ∈ Finset.univ.image f, a := by
      symm
      simpa using
        (Finset.prod_image (s := Finset.univ) (g := f)
          (f := fun a : ℕ => a) (fun i _ j _ h => hinjF h))
    _ = ∏ a ∈ values, a := by rw [himage]
    _ = 36 := by norm_num [values]

theorem fallingProduct6_not_square {n : ℕ} (hn : 6 ≤ n) :
    ¬ IsKthPower (fallingProduct6 n) 2 := by
  intro h
  have hsq : IsKthPower (descendingProduct n 6) 2 := by
    simpa [fallingProduct6_eq_descendingProduct] using h
  let r := n % 5
  have hr : n % 5 = r := rfl
  by_cases hr0 : r = 0
  · have hparts := four_interior_freeParts_prod hn hsq (by simpa [r] using hr0)
    let free : Fin 4 → ℕ := fun j => kFreePart (n - ((j : ℕ) + 1)) 2
    let root : Fin 4 → ℕ := fun j => kRootPart (n - ((j : ℕ) + 1)) 2
    have hparts' : (∏ j : Fin 4, free j) = 36 := by
      simpa [free] using hparts
    have hterm (j : Fin 4) :
        n - ((j : ℕ) + 1) = free j * root j ^ 2 := by
      dsimp [free, root]
      apply eq_kFreePart_mul_kRootPart_pow
      omega
    have hproduct :
        (Finset.univ.prod fun j : Fin 4 => n - ((j : ℕ) + 1)) =
          (Finset.univ.prod fun j : Fin 4 => free j) *
            (Finset.univ.prod fun j : Fin 4 => root j) ^ 2 := by
      calc
        _ = Finset.univ.prod (fun j : Fin 4 => free j * root j ^ 2) := by
          apply Finset.prod_congr rfl
          intro j hj
          exact hterm j
        _ = (Finset.univ.prod fun j : Fin 4 => free j) *
            (Finset.univ.prod fun j : Fin 4 => root j ^ 2) := by
          rw [Finset.prod_mul_distrib]
        _ = (Finset.univ.prod fun j : Fin 4 => free j) *
            (Finset.univ.prod fun j : Fin 4 => root j) ^ 2 := by
          rw [← Finset.prod_pow]
    have hproductSquare : ∃ x : ℕ,
        (Finset.univ.prod fun j : Fin 4 => n - ((j : ℕ) + 1)) = x ^ 2 := by
      refine ⟨6 * (Finset.univ.prod fun j : Fin 4 => root j), ?_⟩
      rw [hproduct, hparts']
      ring
    let m := n - 4
    have hinner :
        (Finset.univ.prod fun j : Fin 4 => n - ((j : ℕ) + 1)) =
          risingProduct4 m := by
      rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => n - (j + 1)) 4]
      simp only [Finset.prod_range_succ]
      have h0 : n - 1 = m + 3 := by dsimp [m]; omega
      have h1 : n - 2 = m + 2 := by dsimp [m]; omega
      have h2 : n - 3 = m + 1 := by dsimp [m]; omega
      have h3 : n - 4 = m := rfl
      rw [h0, h1, h2, h3]
      simp [risingProduct4]
      ring
    rcases hproductSquare with ⟨x, hx⟩
    have hmPos : 1 ≤ m := by dsimp [m]; omega
    have hnotSquare := risingProduct4_not_square (n := m) hmPos
    exact hnotSquare ⟨x, by simpa [hinner] using hx⟩
  · have hrlt : n % 5 < 5 := Nat.mod_lt _ (by decide)
    have hrpos : 0 < n % 5 := Nat.pos_of_ne_zero (by simpa [r] using hr0)
    let indices : Fin 5 → ℕ :=
      fun j => if (j : ℕ) < n % 5 then (j : ℕ) else (j : ℕ) + 1
    have hbound (j : Fin 5) : indices j < 6 := by
      dsimp [indices]
      split_ifs <;> omega
    have hinj : Function.Injective indices := by
      intro i j h
      dsimp [indices] at h
      split_ifs at h <;> apply Fin.ext <;> omega
    have hnot5 (j : Fin 5) : ¬ 5 ∣ n - indices j := by
      intro hdiv
      have hcases := fiveDivisor_index hn (hbound j) hr hdiv
      rcases hcases with h | ⟨hzero, hfive⟩
      · have hne : indices j ≠ n % 5 := by
          dsimp [indices]
          split_ifs <;> omega
        exact hne h
      · exact hr0 (by simpa [r] using hzero)
    exact five_nonFive_indices_impossible hn hsq indices hbound hinj hnot5

theorem term_isCube_of_not_two_three {n i : ℕ}
    (hn : 4 ≤ n) (hi : i < 4)
    (hpow : IsKthPower (descendingProduct n 4) 3)
    (hnot2 : ¬ 2 ∣ n - i) (hnot3 : ¬ 3 ∣ n - i) :
    IsCube (n - i) := by
  have hpow' : IsKthPower (n - i) 3 := by
    apply (isKthPower_iff_factorization_mod_eq_zero (by decide : 0 < 3)).2
    intro p hp
    by_cases hp2 : p = 2
    · subst p
      rw [Nat.factorization_eq_zero_of_not_dvd hnot2]
    · by_cases hp3 : p = 3
      · subst p
        rw [Nat.factorization_eq_zero_of_not_dvd hnot3]
      · have hpk : 4 ≤ p := by
          by_contra hlt
          have hlt : p < 4 := Nat.lt_of_not_ge hlt
          interval_cases p <;> norm_num at *
        exact factorization_mod_eq_zero_of_large_prime
          hn (by decide : 0 < 3) hp hi hpow hpk
  simpa [IsCube, IsKthPower] using hpow'

theorem term_isCube_of_not_two_three_len5 {n i : ℕ}
    (hn : 5 ≤ n) (hi : i < 5)
    (hpow : IsKthPower (descendingProduct n 5) 3)
    (hnot2 : ¬ 2 ∣ n - i) (hnot3 : ¬ 3 ∣ n - i) :
    IsCube (n - i) := by
  have hpow' : IsKthPower (n - i) 3 := by
    apply (isKthPower_iff_factorization_mod_eq_zero (by decide : 0 < 3)).2
    intro p hp
    by_cases hp2 : p = 2
    · subst p
      rw [Nat.factorization_eq_zero_of_not_dvd hnot2]
    · by_cases hp3 : p = 3
      · subst p
        rw [Nat.factorization_eq_zero_of_not_dvd hnot3]
      · have hpk : 5 ≤ p := by
          by_contra hlt
          have hlt : p < 5 := Nat.lt_of_not_ge hlt
          interval_cases p <;> norm_num at *
        exact factorization_mod_eq_zero_of_large_prime
          hn (by decide : 0 < 3) hp hi hpow hpk
  simpa [IsCube, IsKthPower] using hpow'

theorem no_two_cubes_with_gap_at_most_four {a b : ℕ}
    (haPos : 0 < a) (hab : a < b) (hgap : b - a ≤ 4)
    (haCube : IsCube a) (hbCube : IsCube b) : False := by
  rcases haCube with ⟨x, hx⟩
  rcases hbCube with ⟨y, hy⟩
  have hxPos : 0 < x := by
    by_contra h
    have hxZero : x = 0 := Nat.eq_zero_of_not_pos h
    rw [hxZero] at hx
    rw [hx] at haPos
    norm_num at haPos
  have hxy : x < y := by
    by_contra h
    have hyx : y ≤ x := Nat.le_of_not_gt h
    have hpow : y ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hyx 3
    rw [← hx, ← hy] at hpow
    omega
  have hstep : x + 1 ≤ y := by omega
  have hpow : (x + 1) ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hstep 3
  have hlarge : x ^ 3 + 7 ≤ y ^ 3 := by nlinarith
  rw [hx, hy] at hgap
  have hupper : y ^ 3 ≤ x ^ 3 + 4 := by omega
  omega

theorem term_isCube_of_two_residue_len5 {n i : ℕ}
    (hn : 5 ≤ n) (hi : i < 5)
    (hpow : IsKthPower (descendingProduct n 5) 3)
    (h2 : (n - i).factorization 2 % 3 = 0)
    (hnot3 : ¬ 3 ∣ n - i) :
    IsCube (n - i) := by
  have hpow' : IsKthPower (n - i) 3 := by
    apply (isKthPower_iff_factorization_mod_eq_zero (by decide : 0 < 3)).2
    intro p hp
    by_cases hp2 : p = 2
    · subst p
      exact h2
    · by_cases hp3 : p = 3
      · subst p
        rw [Nat.factorization_eq_zero_of_not_dvd hnot3]
      · have hpk : 5 ≤ p := by
          by_contra hlt
          have hlt : p < 5 := Nat.lt_of_not_ge hlt
          interval_cases p <;> norm_num at *
        exact factorization_mod_eq_zero_of_large_prime
          hn (by decide : 0 < 3) hp hi hpow hpk
  simpa [IsCube, IsKthPower] using hpow'

theorem two_terms_cube_of_len5 {n i j : ℕ}
    (hn : 5 ≤ n) (hi : i < 5) (hj : j < 5)
    (hpow : IsKthPower (descendingProduct n 5) 3)
    (h2 : ((n - i).factorization 2 + (n - j).factorization 2) % 3 = 0)
    (hnot3i : ¬ 3 ∣ n - i) (hnot3j : ¬ 3 ∣ n - j) :
    IsCube ((n - i) * (n - j)) := by
  have hiPos : n - i ≠ 0 := by omega
  have hjPos : n - j ≠ 0 := by omega
  have hpow' : IsKthPower ((n - i) * (n - j)) 3 := by
    apply (isKthPower_iff_factorization_mod_eq_zero (by decide : 0 < 3)).2
    intro p hp
    by_cases hp2 : p = 2
    · subst p
      rw [Nat.factorization_mul hiPos hjPos, Finsupp.add_apply]
      exact h2
    · by_cases hp3 : p = 3
      · subst p
        simp [Nat.factorization_mul hiPos hjPos,
          Nat.factorization_eq_zero_of_not_dvd hnot3i,
          Nat.factorization_eq_zero_of_not_dvd hnot3j]
      · have hpk : 5 ≤ p := by
          by_contra hlt
          have hlt : p < 5 := Nat.lt_of_not_ge hlt
          interval_cases p <;> norm_num at *
        have hleft := factorization_mod_eq_zero_of_large_prime
          hn (by decide : 0 < 3) hp hi hpow hpk
        have hright := factorization_mod_eq_zero_of_large_prime
          hn (by decide : 0 < 3) hp hj hpow hpk
        rw [Nat.factorization_mul hiPos hjPos]
        simp [Nat.add_mod, hleft, hright]
  simpa [IsCube, IsKthPower] using hpow'

theorem kFreePart_eq_two_of_len5 {n i : ℕ}
    (hn : 5 ≤ n) (hi : i < 5)
    (hpow : IsKthPower (descendingProduct n 5) 3)
    (h2 : (n - i).factorization 2 % 3 = 1)
    (hnot3 : ¬ 3 ∣ n - i) :
    kFreePart (n - i) 3 = 2 := by
  have hlarge (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
      (n - i).factorization p % 3 = 0 := by
    have hpk : 5 ≤ p := by
      by_contra hlt
      have hlt : p < 5 := Nat.lt_of_not_ge hlt
      interval_cases p <;> norm_num at *
    exact factorization_mod_eq_zero_of_large_prime
      hn (by decide : 0 < 3) hp hi hpow hpk
  have hfact : (kFreePart (n - i) 3).factorization = (2 : ℕ).factorization := by
    ext p
    by_cases hp : p.Prime
    · by_cases hp2 : p = 2
      · subst p
        rw [factorization_kFreePart (by norm_num : Nat.Prime 2), h2]
        norm_num [Nat.prime_two.factorization]
      · by_cases hp3 : p = 3
        · subst p
          rw [factorization_kFreePart (by norm_num : Nat.Prime 3)]
          rw [Nat.factorization_eq_zero_of_not_dvd hnot3]
          norm_num
        · rw [factorization_kFreePart hp, hlarge p hp hp2 hp3]
          have hnotdvd : ¬ p ∣ 2 := by
            intro hd
            have hple : p ≤ 2 := Nat.le_of_dvd (by norm_num) hd
            exact hp2 (Nat.le_antisymm hple hp.two_le)
          rw [Nat.factorization_eq_zero_of_not_dvd hnotdvd]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  have hfreePos : 0 < kFreePart (n - i) 3 := by
    unfold kFreePart
    exact Finset.prod_pos fun p hp =>
      Nat.pow_pos (Nat.pos_of_mem_primeFactors hp)
  exact Nat.eq_of_factorization_eq' hfreePos.ne' (by norm_num) hfact

theorem factorization_two_eq_of_exact_power_dvd {n k : ℕ}
    (hn : n ≠ 0) (hdiv : 2 ^ k ∣ n) (hnot : ¬ 2 ^ (k + 1) ∣ n) :
    n.factorization 2 = k := by
  have hge : k ≤ n.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp hdiv
  have hlt : n.factorization 2 < k + 1 := by
    by_contra hbound
    apply hnot
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr (by omega)
  omega

theorem factorization_two_eq_one_of_mod_four_two {n : ℕ}
    (hn : n ≠ 0) (hmod : n % 4 = 2) :
    n.factorization 2 = 1 := by
  have hmod2 : n % 2 = 0 := by omega
  have hdiv2 : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hmod2
  have hnot4 : ¬ 4 ∣ n := by
    intro hdiv
    have hmod' := Nat.mod_eq_zero_of_dvd hdiv
    omega
  apply factorization_two_eq_of_exact_power_dvd hn
  · simpa using hdiv2
  · intro hdiv
    apply hnot4
    simpa using hdiv

theorem factorization_two_eq_two_of_mod_eight_four {n : ℕ}
    (hn : n ≠ 0) (hmod : n % 8 = 4) :
    n.factorization 2 = 2 := by
  have hmod4 : n % 4 = 0 := by omega
  have hdiv4 : 4 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hmod4
  have hnot8 : ¬ 8 ∣ n := by
    intro hdiv
    have hmod' := Nat.mod_eq_zero_of_dvd hdiv
    omega
  apply factorization_two_eq_of_exact_power_dvd hn
  · simpa using hdiv4
  · intro hdiv
    apply hnot8
    simpa using hdiv

theorem not_dvd_three_of_mod_add {n r k : ℕ}
    (hmod : n % 3 = r) (hres : (r + k) % 3 ≠ 0) :
    ¬ 3 ∣ n + k := by
  intro hdiv
  have hterm : (n + k) % 3 = (r + k) % 3 := by omega
  have hzero := Nat.mod_eq_zero_of_dvd hdiv
  rw [hterm] at hzero
  exact hres hzero

theorem risingTerm_isCube_len5 {n k : ℕ}
    (hn : 5 ≤ n) (hk : k ≤ 4)
    (hpow : IsKthPower (descendingProduct (n + 4) 5) 3)
    (hnot2 : ¬ 2 ∣ n + k) (hnot3 : ¬ 3 ∣ n + k) :
    IsCube (n + k) := by
  have hterm := term_isCube_of_not_two_three_len5
    (n := n + 4) (i := 4 - k) (by omega) (by omega) hpow
    (by simpa [show n + 4 - (4 - k) = n + k by omega] using hnot2)
    (by simpa [show n + 4 - (4 - k) = n + k by omega] using hnot3)
  simpa [show n + 4 - (4 - k) = n + k by omega] using hterm

theorem risingTerm_isCube_of_two_residue_len5 {n k : ℕ}
    (hn : 5 ≤ n) (hk : k ≤ 4)
    (hpow : IsKthPower (descendingProduct (n + 4) 5) 3)
    (h2 : (n + k).factorization 2 % 3 = 0)
    (hnot3 : ¬ 3 ∣ n + k) :
    IsCube (n + k) := by
  have hterm := term_isCube_of_two_residue_len5
    (n := n + 4) (i := 4 - k) (by omega) (by omega) hpow
    (by simpa [show n + 4 - (4 - k) = n + k by omega] using h2)
    (by simpa [show n + 4 - (4 - k) = n + k by omega] using hnot3)
  simpa [show n + 4 - (4 - k) = n + k by omega] using hterm

theorem risingTerm_freePart_two_len5 {n k : ℕ}
    (hn : 5 ≤ n) (hk : k ≤ 4)
    (hpow : IsKthPower (descendingProduct (n + 4) 5) 3)
    (h2 : (n + k).factorization 2 % 3 = 1)
    (hnot3 : ¬ 3 ∣ n + k) :
    kFreePart (n + k) 3 = 2 := by
  have hterm := kFreePart_eq_two_of_len5
    (n := n + 4) (i := 4 - k) (by omega) (by omega) hpow
    (by simpa [show n + 4 - (4 - k) = n + k by omega] using h2)
    (by simpa [show n + 4 - (4 - k) = n + k by omega] using hnot3)
  simpa [show n + 4 - (4 - k) = n + k by omega] using hterm

theorem risingProduct5_not_cube_of_odd {n : ℕ}
    (hn : 5 ≤ n) (hodd : n % 2 = 1) :
    ¬ IsCube (risingProduct5 n) := by
  intro hcube
  have hpow : IsKthPower (descendingProduct (n + 4) 5) 3 := by
    rw [← risingProduct5_eq_descendingProduct]
    simpa [IsCube, IsKthPower] using hcube
  have hnot2 (k : ℕ) (hk : k % 2 = 0) : ¬ 2 ∣ n + k := by
    intro hdiv
    have hmod := Nat.mod_eq_zero_of_dvd hdiv
    have hoddTerm : (n + k) % 2 = 1 := by omega
    omega
  have hcase : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hcase with hmod | hmod | hmod
  · have hnot3₂ : ¬ 3 ∣ n + 2 :=
      not_dvd_three_of_mod_add (n := n) (r := 0) (k := 2) hmod (by norm_num)
    have hnot3₄ : ¬ 3 ∣ n + 4 :=
      not_dvd_three_of_mod_add (n := n) (r := 0) (k := 4) hmod (by norm_num)
    have hc₂ := risingTerm_isCube_len5 hn (by omega) hpow
      (hnot2 2 (by decide)) hnot3₂
    have hc₄ := risingTerm_isCube_len5 hn (by omega) hpow
      (hnot2 4 (by decide)) hnot3₄
    exact no_two_cubes_with_gap_at_most_four
      (by omega) (by omega) (by omega) hc₂ hc₄
  · have hnot3₀ : ¬ 3 ∣ n :=
      not_dvd_three_of_mod_add (n := n) (r := 1) (k := 0) hmod (by norm_num)
    have hnot3₄ : ¬ 3 ∣ n + 4 :=
      not_dvd_three_of_mod_add (n := n) (r := 1) (k := 4) hmod (by norm_num)
    have hc₀ := risingTerm_isCube_len5 hn (by omega) hpow
      (hnot2 0 (by decide)) hnot3₀
    have hc₄ := risingTerm_isCube_len5 hn (by omega) hpow
      (hnot2 4 (by decide)) hnot3₄
    exact no_two_cubes_with_gap_at_most_four
      (by omega) (by omega) (by omega) hc₀ hc₄
  · have hnot3₀ : ¬ 3 ∣ n :=
      not_dvd_three_of_mod_add (n := n) (r := 2) (k := 0) hmod (by norm_num)
    have hnot3₂ : ¬ 3 ∣ n + 2 :=
      not_dvd_three_of_mod_add (n := n) (r := 2) (k := 2) hmod (by norm_num)
    have hc₀ := risingTerm_isCube_len5 hn (by omega) hpow
      (hnot2 0 (by decide)) hnot3₀
    have hc₂ := risingTerm_isCube_len5 hn (by omega) hpow
      (hnot2 2 (by decide)) hnot3₂
    exact no_two_cubes_with_gap_at_most_four
      (by omega) (by omega) (by omega) hc₀ hc₂

theorem factorization_total_two_mod_len5 {n : ℕ}
    (hn : 5 ≤ n) (hpow : IsKthPower (descendingProduct (n + 4) 5) 3)
    (hnot2₁ : ¬ 2 ∣ n + 1) (hnot2₃ : ¬ 2 ∣ n + 3) :
    ((n + 4).factorization 2 + (n + 2).factorization 2 +
      n.factorization 2) % 3 = 0 := by
  have htotal := (isKthPower_iff_factorization_mod_eq_zero
    (by decide : 0 < 3)).1 hpow 2 Nat.prime_two
  rw [factorization_descendingProduct (by omega : 5 ≤ n + 4)] at htotal
  have hsum :
      (∑ i ∈ Finset.range 5, (n + 4 - i).factorization 2) =
        (n + 4).factorization 2 + (n + 3).factorization 2 +
          (n + 2).factorization 2 + (n + 1).factorization 2 +
          n.factorization 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.sub_zero, zero_add]
    rw [show n + 4 - 1 = n + 3 by omega,
      show n + 4 - 2 = n + 2 by omega,
      show n + 4 - 3 = n + 1 by omega,
      show n + 4 - 4 = n by omega]
  rw [hsum, Nat.factorization_eq_zero_of_not_dvd hnot2₁,
    Nat.factorization_eq_zero_of_not_dvd hnot2₃] at htotal
  exact htotal

theorem isKthPower_mul {a b k : ℕ}
    (ha : IsKthPower a k) (hb : IsKthPower b k) :
    IsKthPower (a * b) k := by
  rcases ha with ⟨x, hx⟩
  rcases hb with ⟨y, hy⟩
  refine ⟨x * y, ?_⟩
  rw [hx, hy]
  ring

theorem no_adjacent_cubes {x y : ℕ}
    (hx : 0 < x) (hxy : y ^ 3 = x ^ 3 + 1) : False := by
  have hno := no_two_cubes_with_gap_at_most_four
    (a := x ^ 3) (b := y ^ 3) (by positivity) (by omega) (by omega)
    ⟨x, rfl⟩ ⟨y, rfl⟩
  exact hno

theorem not_cube_between_consecutive_cubes {a m : ℕ}
    (hlo : a ^ 3 < m) (hhi : m < (a + 1) ^ 3) :
    ¬ IsCube m := by
  rintro ⟨x, hx⟩
  by_cases hle : x ≤ a
  · have hpow : x ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left hle 3
    omega
  · have hge : a + 1 ≤ x := by omega
    have hpow : (a + 1) ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left hge 3
    omega

theorem isKthPower_mul_left_cancel {a b k : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hk : 0 < k)
    (haPow : IsKthPower a k) (habPow : IsKthPower (a * b) k) :
    IsKthPower b k := by
  apply (isKthPower_iff_factorization_mod_eq_zero hk).2
  intro p hp
  have hA := (isKthPower_iff_factorization_mod_eq_zero hk).1 haPow p hp
  have hAB := (isKthPower_iff_factorization_mod_eq_zero hk).1 habPow p hp
  rw [Nat.factorization_mul ha hb] at hAB
  simpa [Nat.add_mod, hA] using hAB

set_option maxHeartbeats 1000000 in
theorem risingProduct5_not_cube_of_even {n : ℕ}
    (hn : 5 ≤ n) (heven : n % 2 = 0) :
    ¬ IsCube (risingProduct5 n) := by
  intro hcube
  have hpow : IsKthPower (descendingProduct (n + 4) 5) 3 := by
    rw [← risingProduct5_eq_descendingProduct]
    simpa [IsCube, IsKthPower] using hcube
  have hnot2Shift (k : ℕ) (hk : k % 2 = 1) : ¬ 2 ∣ n + k := by
    intro hdiv
    have hmod := Nat.mod_eq_zero_of_dvd hdiv
    have hmodTerm : (n + k) % 2 = 1 := by omega
    omega
  have hnot2₁ : ¬ 2 ∣ n + 1 := hnot2Shift 1 (by decide)
  have hnot2₃ : ¬ 2 ∣ n + 3 := hnot2Shift 3 (by decide)
  have htotalV := factorization_total_two_mod_len5 hn hpow hnot2₁ hnot2₃
  have hmod3cases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hmod3ne1 : n % 3 ≠ 1 := by
    intro hmod
    have hnot3₁ : ¬ 3 ∣ n + 1 :=
      not_dvd_three_of_mod_add (n := n) (r := 1) (k := 1) hmod (by norm_num)
    have hnot3₃ : ¬ 3 ∣ n + 3 :=
      not_dvd_three_of_mod_add (n := n) (r := 1) (k := 3) hmod (by norm_num)
    have hc₁ := risingTerm_isCube_len5 hn (by omega) hpow hnot2₁ hnot3₁
    have hc₃ := risingTerm_isCube_len5 hn (by omega) hpow hnot2₃ hnot3₃
    exact no_two_cubes_with_gap_at_most_four
      (by omega) (by omega) (by omega) hc₁ hc₃
  have hmod3cases' : n % 3 = 0 ∨ n % 3 = 2 := by omega
  have hcase8 : n % 8 = 0 ∨ n % 8 = 2 ∨ n % 8 = 4 ∨ n % 8 = 6 := by omega
  have hA (hAres : n % 8 = 2 ∨ n % 8 = 6) : False := by
    have hmod4n : n % 4 = 2 := by omega
    have hmod4n4 : (n + 4) % 4 = 2 := by omega
    have hvn : n.factorization 2 = 1 :=
      factorization_two_eq_one_of_mod_four_two (by omega) hmod4n
    have hvn4 : (n + 4).factorization 2 = 1 :=
      factorization_two_eq_one_of_mod_four_two (by omega) hmod4n4
    have hvn2 : (n + 2).factorization 2 % 3 = 1 := by
      rw [hvn, hvn4] at htotalV
      omega
    rcases hmod3cases' with hmod | hmod
    · have hnot3₂ := not_dvd_three_of_mod_add
        (n := n) (r := 0) (k := 2) hmod (by norm_num)
      have hnot3₄ := not_dvd_three_of_mod_add
        (n := n) (r := 0) (k := 4) hmod (by norm_num)
      have hfree₂ := risingTerm_freePart_two_len5
        (n := n) (k := 2) hn (by omega) hpow hvn2 hnot3₂
      have hvn4mod : (n + 4).factorization 2 % 3 = 1 := by
        rw [hvn4]
      have hfree₄ := risingTerm_freePart_two_len5
        (n := n) (k := 4) hn (by omega) hpow hvn4mod hnot3₄
      have hdec₂ : n + 2 = 2 * kRootPart (n + 2) 3 ^ 3 := by
        have hd := eq_kFreePart_mul_kRootPart_pow (k := 3) (by omega : n + 2 ≠ 0)
        rw [hfree₂] at hd
        exact hd
      have hdec₄ : n + 4 = 2 * kRootPart (n + 4) 3 ^ 3 := by
        have hd := eq_kFreePart_mul_kRootPart_pow (k := 3) (by omega : n + 4 ≠ 0)
        rw [hfree₄] at hd
        exact hd
      have hxpos : 0 < kRootPart (n + 2) 3 := by
        dsimp [kRootPart]
        exact Finset.prod_pos fun p hp =>
          Nat.pow_pos (Nat.pos_of_mem_primeFactors hp)
      have hadj : kRootPart (n + 4) 3 ^ 3 =
          kRootPart (n + 2) 3 ^ 3 + 1 := by
        nlinarith
      exact no_adjacent_cubes hxpos hadj
    · have hnot3₀ := not_dvd_three_of_mod_add
        (n := n) (r := 2) (k := 0) hmod (by norm_num)
      have hnot3₂ := not_dvd_three_of_mod_add
        (n := n) (r := 2) (k := 2) hmod (by norm_num)
      have hvnmod : n.factorization 2 % 3 = 1 := by
        rw [hvn]
      have hfree₀ := risingTerm_freePart_two_len5
        (n := n) (k := 0) hn (by omega) hpow hvnmod hnot3₀
      have hfree₂ := risingTerm_freePart_two_len5
        (n := n) (k := 2) hn (by omega) hpow hvn2 hnot3₂
      have hdec₀ : n = 2 * kRootPart n 3 ^ 3 := by
        have hd := eq_kFreePart_mul_kRootPart_pow (k := 3) (by omega : n ≠ 0)
        rw [show n + 0 = n by omega] at hfree₀
        rw [hfree₀] at hd
        exact hd
      have hdec₂ : n + 2 = 2 * kRootPart (n + 2) 3 ^ 3 := by
        have hd := eq_kFreePart_mul_kRootPart_pow (k := 3) (by omega : n + 2 ≠ 0)
        rw [hfree₂] at hd
        exact hd
      have hxpos : 0 < kRootPart n 3 := by
        dsimp [kRootPart]
        exact Finset.prod_pos fun p hp =>
          Nat.pow_pos (Nat.pos_of_mem_primeFactors hp)
      have hadj : kRootPart (n + 2) 3 ^ 3 =
          kRootPart n 3 ^ 3 + 1 := by
        nlinarith
      exact no_adjacent_cubes hxpos hadj
  rcases hcase8 with h0 | h2 | h4 | h6
  · have hvn2 : (n + 2).factorization 2 = 1 :=
      factorization_two_eq_one_of_mod_four_two (by omega) (by omega)
    have hvn4 : (n + 4).factorization 2 = 2 :=
      factorization_two_eq_two_of_mod_eight_four (by omega) (by omega)
    have hvn : n.factorization 2 % 3 = 0 := by
      rw [hvn2, hvn4] at htotalV
      omega
    have hvn2mod : (n + 2).factorization 2 % 3 = 1 := by
      rw [hvn2]
    have hvn4mod : (n + 4).factorization 2 % 3 = 2 := by
      rw [hvn4]
    rcases hmod3cases' with hmod | hmod
    · have hnot3₂ := not_dvd_three_of_mod_add
        (n := n) (r := 0) (k := 2) hmod (by norm_num)
      have hnot3₄ := not_dvd_three_of_mod_add
        (n := n) (r := 0) (k := 4) hmod (by norm_num)
      have hpair := two_terms_cube_of_len5
        (n := n + 4) (i := 2) (j := 0) (by omega) (by decide) (by decide)
        hpow (by
          rw [show n + 4 - 2 = n + 2 by omega]
          simp [hvn2, hvn4])
        (by simpa [show n + 4 - 2 = n + 2 by omega] using hnot3₂)
        (by simpa using hnot3₄)
      have hpair' : IsCube ((n + 2) * (n + 4)) := by
        simpa [show n + 4 - 2 = n + 2 by omega] using hpair
      have hc₁ := risingTerm_isCube_len5 hn (by omega) hpow hnot2₁
        (not_dvd_three_of_mod_add (n := n) (r := 0) (k := 1) hmod (by norm_num))
      have htriple : IsCube ((n + 1) * ((n + 2) * (n + 4))) := by
        have hmul := isKthPower_mul
          (by simpa [IsCube, IsKthPower] using hc₁)
          (by simpa [IsCube, IsKthPower] using hpair')
        simpa [IsCube, IsKthPower, Nat.mul_assoc] using hmul
      exact not_cube_between_consecutive_cubes
        (a := n + 2) (m := (n + 1) * ((n + 2) * (n + 4)))
        (by nlinarith) (by nlinarith) htriple
    · have hnot3₀ := not_dvd_three_of_mod_add
        (n := n) (r := 2) (k := 0) hmod (by norm_num)
      have hnot3₃ := not_dvd_three_of_mod_add
        (n := n) (r := 2) (k := 3) hmod (by norm_num)
      have hc₀ := risingTerm_isCube_of_two_residue_len5
        (n := n) (k := 0) hn (by omega) hpow hvn hnot3₀
      have hc₃ := risingTerm_isCube_len5 hn (by omega) hpow hnot2₃ hnot3₃
      have htriple := isKthPower_mul_left_cancel
        (a := n) (b := (n + 3) * ((n + 1) * (n + 2) * (n + 4))) (k := 3)
        (by omega) (by positivity) (by decide)
        (by simpa [IsCube, IsKthPower] using hc₀)
        (by
          have hfactor : risingProduct5 n =
              n * ((n + 3) * ((n + 1) * (n + 2) * (n + 4))) := by
            dsimp [risingProduct5]
            ring
          rw [← hfactor]
          simpa [IsCube, IsKthPower] using hcube)
      have htriple' := isKthPower_mul_left_cancel
        (a := n + 3) (b := (n + 1) * (n + 2) * (n + 4)) (k := 3)
        (by omega) (by positivity) (by decide)
        (by simpa [IsCube, IsKthPower] using hc₃) htriple
      have hmiddle := not_cube_between_consecutive_cubes
        (a := n + 2) (m := (n + 1) * (n + 2) * (n + 4))
        (by nlinarith) (by nlinarith)
      exact hmiddle (by simpa [IsCube, IsKthPower] using htriple')
  · exact hA (Or.inl h2)
  · have hvn : n.factorization 2 = 2 :=
      factorization_two_eq_two_of_mod_eight_four (by omega) h4
    have hvn2 : (n + 2).factorization 2 = 1 :=
      factorization_two_eq_one_of_mod_four_two (by omega) (by omega)
    have hvn4 : (n + 4).factorization 2 % 3 = 0 := by
      rw [hvn, hvn2] at htotalV
      omega
    rcases hmod3cases' with hmod | hmod
    · have hnot3₁ := not_dvd_three_of_mod_add
        (n := n) (r := 0) (k := 1) hmod (by norm_num)
      have hnot3₄ := not_dvd_three_of_mod_add
        (n := n) (r := 0) (k := 4) hmod (by norm_num)
      have hc₁ := risingTerm_isCube_len5 hn (by omega) hpow hnot2₁ hnot3₁
      have hc₄ := risingTerm_isCube_of_two_residue_len5 hn (by omega)
        hpow hvn4 hnot3₄
      have htriple : IsCube (n * (n + 2) * (n + 3)) := by
        have hfactor : risingProduct5 n =
            (n + 1) * ((n + 4) * (n * (n + 2) * (n + 3))) := by
          dsimp [risingProduct5]
          ring
        have hmul : IsKthPower
            ((n + 1) * ((n + 4) * (n * (n + 2) * (n + 3)))) 3 := by
          rw [← hfactor]
          simpa [IsCube, IsKthPower] using hcube
        have hrem := isKthPower_mul_left_cancel
          (by omega) (by positivity) (by decide)
          (by simpa [IsCube, IsKthPower] using hc₁) hmul
        have hrem' := isKthPower_mul_left_cancel
          (by omega) (by positivity) (by decide)
          (by simpa [IsCube, IsKthPower] using hc₄) hrem
        simpa [IsCube, IsKthPower] using hrem'
      have hlo : (n + 1) ^ 3 < n * (n + 2) * (n + 3) := by nlinarith
      have hhi : n * (n + 2) * (n + 3) < (n + 2) ^ 3 := by nlinarith
      exact not_cube_between_consecutive_cubes hlo hhi htriple
    · have hnot3₀ := not_dvd_three_of_mod_add
        (n := n) (r := 2) (k := 0) hmod (by norm_num)
      have hnot3₂ := not_dvd_three_of_mod_add
        (n := n) (r := 2) (k := 2) hmod (by norm_num)
      have hpair := two_terms_cube_of_len5
        (n := n + 4) (i := 4) (j := 2) (by omega) (by decide) (by decide)
        hpow (by
          simpa [show n + 4 - 4 = n by omega,
            show n + 4 - 2 = n + 2 by omega] using
            (show (n.factorization 2 + (n + 2).factorization 2) % 3 = 0 by
              rw [hvn, hvn2]
              ))
        (by simpa [show n + 4 - 4 = n by omega] using hnot3₀)
        (by simpa [show n + 4 - 2 = n + 2 by omega] using hnot3₂)
      have hpair' : IsCube (n * (n + 2)) := by
        simpa [show n + 4 - 4 = n by omega,
          show n + 4 - 2 = n + 2 by omega] using hpair
      have hnot3₃ := not_dvd_three_of_mod_add
        (n := n) (r := 2) (k := 3) hmod (by norm_num)
      have hc₃ := risingTerm_isCube_len5 hn (by omega) hpow hnot2₃ hnot3₃
      have htriple : IsCube (n * (n + 2) * (n + 3)) := by
        have hmul := isKthPower_mul
          (by simpa [IsCube, IsKthPower] using hpair')
          (by simpa [IsCube, IsKthPower] using hc₃)
        simpa [IsCube, IsKthPower, Nat.mul_assoc] using hmul
      have hlo : (n + 1) ^ 3 < n * (n + 2) * (n + 3) := by nlinarith
      have hhi : n * (n + 2) * (n + 3) < (n + 2) ^ 3 := by nlinarith
      exact not_cube_between_consecutive_cubes hlo hhi htriple
  · exact hA (Or.inr h6)

theorem risingProduct4_not_cube {n : ℕ} (hn : 4 ≤ n) :
    ¬ IsCube (risingProduct4 n) := by
  intro hcube
  have hpow : IsKthPower (descendingProduct (n + 3) 4) 3 := by
    rw [← risingProduct4_eq_descendingProduct]
    simpa [IsCube, IsKthPower] using hcube
  by_cases heven : n % 2 = 0
  · have hnot2₁ : ¬ 2 ∣ n + 1 := by
      intro hdiv
      have hmod := Nat.mod_eq_zero_of_dvd hdiv
      omega
    have hnot2₃ : ¬ 2 ∣ n + 3 := by
      intro hdiv
      have hmod := Nat.mod_eq_zero_of_dvd hdiv
      omega
    have hnot3₁ : ¬ 3 ∣ n + 1 := by
      intro hdiv
      have hnot3₃ : ¬ 3 ∣ n + 3 := by
        intro hdiv₃
        have htwo : 3 ∣ 2 := by
          have hsub := Nat.dvd_sub hdiv₃ hdiv
          simp at hsub
        norm_num at htwo
      have hc₃ := term_isCube_of_not_two_three
        (n := n + 3) (i := 0) (by omega) (by decide) hpow hnot2₃ hnot3₃
      have hfactor : risingProduct4 n = (n + 3) * risingProduct3 n := by
        dsimp [risingProduct4, risingProduct3]
        ring
      have hmul : IsKthPower ((n + 3) * risingProduct3 n) 3 := by
        rw [← hfactor]
        simpa [IsCube, IsKthPower] using hcube
      have hthree : IsKthPower (risingProduct3 n) 3 :=
        isKthPower_mul_left_cancel (by omega)
          (by
            have hnPos : 0 < n := by omega
            dsimp [risingProduct3]
            positivity)
          (by decide)
          (by simpa [IsCube, IsKthPower] using hc₃) hmul
      exact (risingProduct3_not_cube (n := n) (by omega)) (by
        simpa [IsCube, IsKthPower] using hthree)
    have hc₁ := term_isCube_of_not_two_three
      (n := n + 3) (i := 2) (by omega) (by decide) hpow hnot2₁ hnot3₁
    have hfactor : risingProduct4 n =
        (n + 1) * (n * (n + 2) * (n + 3)) := by
      dsimp [risingProduct4]
      ring
    have hmul : IsKthPower ((n + 1) * (n * (n + 2) * (n + 3))) 3 := by
      rw [← hfactor]
      simpa [IsCube, IsKthPower] using hcube
    have hrem : IsKthPower (n * (n + 2) * (n + 3)) 3 :=
      isKthPower_mul_left_cancel (by omega) (by positivity) (by decide)
        (by simpa [IsCube, IsKthPower] using hc₁) hmul
    have hlo : (n + 1) ^ 3 < n * (n + 2) * (n + 3) := by nlinarith
    have hhi : n * (n + 2) * (n + 3) < (n + 2) ^ 3 := by nlinarith
    exact not_cube_between_consecutive_cubes hlo hhi (by
      simpa [IsCube, IsKthPower] using hrem)
  · have hodd : n % 2 = 1 := by omega
    have hnot2₀ : ¬ 2 ∣ n := by
      intro hdiv
      have hmod := Nat.mod_eq_zero_of_dvd hdiv
      omega
    have hnot2₂ : ¬ 2 ∣ n + 2 := by
      intro hdiv
      have hmod := Nat.mod_eq_zero_of_dvd hdiv
      omega
    have hnot3₂ : ¬ 3 ∣ n + 2 := by
      intro hdiv
      have hnot3₀ : ¬ 3 ∣ n := by
        intro hdiv₀
        have htwo : 3 ∣ 2 := by
          have hsub := Nat.dvd_sub hdiv hdiv₀
          simp at hsub
        norm_num at htwo
      have hc₀ := term_isCube_of_not_two_three
        (n := n + 3) (i := 3) (by omega) (by decide) hpow hnot2₀ hnot3₀
      have hfactor : risingProduct4 n = n * risingProduct3 (n + 1) := by
        dsimp [risingProduct4, risingProduct3]
        ring
      have hmul : IsKthPower (n * risingProduct3 (n + 1)) 3 := by
        rw [← hfactor]
        simpa [IsCube, IsKthPower] using hcube
      have hthree : IsKthPower (risingProduct3 (n + 1)) 3 :=
        isKthPower_mul_left_cancel (by omega)
          (by
            have hnPos : 0 < n + 1 := by omega
            dsimp [risingProduct3]
            positivity)
          (by decide)
          (by simpa [IsCube, IsKthPower] using hc₀) hmul
      exact (risingProduct3_not_cube (n := n + 1) (by omega)) (by
        simpa [IsCube, IsKthPower] using hthree)
    have hc₂ := term_isCube_of_not_two_three
      (n := n + 3) (i := 1) (by omega) (by decide) hpow hnot2₂ hnot3₂
    have hfactor : risingProduct4 n =
        (n + 2) * (n * (n + 1) * (n + 3)) := by
      dsimp [risingProduct4]
      ring
    have hmul : IsKthPower ((n + 2) * (n * (n + 1) * (n + 3))) 3 := by
      rw [← hfactor]
      simpa [IsCube, IsKthPower] using hcube
    have hrem : IsKthPower (n * (n + 1) * (n + 3)) 3 :=
      isKthPower_mul_left_cancel (by omega) (by positivity) (by decide)
        (by simpa [IsCube, IsKthPower] using hc₂) hmul
    have hlo : (n + 1) ^ 3 < n * (n + 1) * (n + 3) := by nlinarith
    have hhi : n * (n + 1) * (n + 3) < (n + 2) ^ 3 := by nlinarith
    exact not_cube_between_consecutive_cubes hlo hhi (by
      simpa [IsCube, IsKthPower] using hrem)

theorem risingProduct5_not_cube {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsCube (risingProduct5 n) := by
  by_cases hlarge : 5 ≤ n
  · by_cases heven : n % 2 = 0
    · exact risingProduct5_not_cube_of_even hlarge heven
    · have hodd : n % 2 = 1 := by omega
      exact risingProduct5_not_cube_of_odd hlarge hodd
  · have hn4 : n ≤ 4 := by omega
    interval_cases n
    all_goals
      norm_num [risingProduct5, IsCube] at hn ⊢
      intro x hx
      have hxlt : x < 20 := by
        by_contra hnot
        have h20 : 20 ≤ x := by omega
        have hpow := Nat.pow_le_pow_left h20 3
        norm_num at hpow
        omega
      interval_cases x <;> norm_num at hx

end TestCodes.ConsecutiveProducts
