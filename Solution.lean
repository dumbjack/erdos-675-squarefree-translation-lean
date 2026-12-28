module

public import Mathlib

@[expose] public section

namespace Erdos675

/--
`IsTranslation A n t` says that $t \geq 1$ and, for all $1 \leq a \leq n$, $a \in A$ if and
only if $a + t \in A$.
-/
def IsTranslation (A : Set ℕ) (n t : ℕ) : Prop :=
  1 ≤ t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n → (a ∈ A ↔ a + t ∈ A)

/--
A set $A \subseteq \mathbb{N}$ has the translation property if, for every $n$, there is an
integer $t_n \geq 1$ such that, for all $1 \leq a \leq n$, $a \in A$ if and only if
$a + t_n \in A$.
-/
def HasTranslationProperty (A : Set ℕ) : Prop :=
  ∀ n : ℕ, ∃ t : ℕ, IsTranslation A n t

private lemma exists_prime_sq_dvd_of_not_squarefree {a : ℕ} (ha0 : a ≠ 0) (ha : ¬ Squarefree a) :
    ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ a := by
  rw [Squarefree] at ha
  push Not at ha
  obtain ⟨x, hx_dvd, hx_nu⟩ := ha
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [ha0] at hx_dvd
  have hx1 : x ≠ 1 := by
    rintro rfl
    exact hx_nu isUnit_one
  refine ⟨x.minFac, Nat.minFac_prime hx1, ?_⟩
  rw [sq]
  exact (mul_dvd_mul (Nat.minFac_dvd x) (Nat.minFac_dvd x)).trans hx_dvd

private lemma not_squarefree_of_prime_sq_dvd {m p : ℕ} (hp : p.Prime) (hd : p ^ 2 ∣ m) :
    ¬ Squarefree m := by
  intro hm
  rw [sq] at hd
  exact hp.not_isUnit (hm p hd)

private def smallPrimeSqProd (P0 : ℕ) : ℕ :=
  ∏ p ∈ (Finset.Icc 1 P0).filter Nat.Prime, p ^ 2

private lemma smallPrimeSqProd_pos (P0 : ℕ) : 0 < smallPrimeSqProd P0 := by
  unfold smallPrimeSqProd
  refine Finset.prod_pos fun p hp => ?_
  have hpr : p.Prime := (Finset.mem_filter.mp hp).2
  exact pow_pos hpr.pos 2

private lemma sq_dvd_smallPrimeSqProd {P0 p : ℕ} (hp : p.Prime) (hle : p ≤ P0) :
    p ^ 2 ∣ smallPrimeSqProd P0 := by
  unfold smallPrimeSqProd
  exact Finset.dvd_prod_of_mem (fun q => q ^ 2)
    (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hle⟩, hp⟩)

private lemma coprime_sq_smallPrimeSqProd {P0 p : ℕ} (hp : p.Prime) (hgt : P0 < p) :
    Nat.Coprime (p ^ 2) (smallPrimeSqProd P0) := by
  unfold smallPrimeSqProd
  refine Nat.Coprime.pow_left 2 (Nat.Coprime.prod_right fun q hq => ?_)
  have hq' := Finset.mem_filter.mp hq
  have hqle : q ≤ P0 := (Finset.mem_Icc.mp hq'.1).2
  have hqp : q.Prime := hq'.2
  exact ((Nat.coprime_primes hp hqp).mpr (by omega)).pow_right 2

private lemma card_filter_sq_dvd_add_mul_le (a M K p : ℕ) (hp : 0 < p)
    (hcop : Nat.Coprime (p ^ 2) M) :
    ((Finset.Icc 1 K).filter (fun k => p ^ 2 ∣ a + k * M)).card ≤ K / p ^ 2 + 1 := by
  set S := (Finset.Icc 1 K).filter (fun k => p ^ 2 ∣ a + k * M)
  have hp2 : 0 < p ^ 2 := pow_pos hp 2
  have hinj : Set.InjOn (fun k => k / p ^ 2) (S : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ hdiv
    have h1 : p ^ 2 ∣ a + k₁ * M := (Finset.mem_filter.mp hk₁).2
    have h2 : p ^ 2 ∣ a + k₂ * M := (Finset.mem_filter.mp hk₂).2
    wlog hle : k₁ ≤ k₂ generalizing k₁ k₂
    · exact (this hk₂ hk₁ hdiv.symm h2 h1 (by omega)).symm
    have hdiff_dvd : p ^ 2 ∣ (k₂ - k₁) * M := by
      have hsub : (a + k₂ * M) - (a + k₁ * M) = (k₂ - k₁) * M := by
        rw [Nat.sub_mul]
        omega
      rw [← hsub]
      exact Nat.dvd_sub h2 h1
    have hdvd : p ^ 2 ∣ k₂ - k₁ := hcop.dvd_of_dvd_mul_right hdiff_dvd
    have hlt : k₂ - k₁ < p ^ 2 := by
      dsimp only at hdiv
      have hm1 := Nat.div_add_mod k₁ (p ^ 2)
      have hm2 := Nat.div_add_mod k₂ (p ^ 2)
      rw [hdiv] at hm1
      have hr2 := Nat.mod_lt k₂ hp2
      have hq1 : p ^ 2 * (k₂ / p ^ 2) ≤ k₁ := Nat.le.intro hm1
      have hq2 : k₂ < p ^ 2 * (k₂ / p ^ 2) + p ^ 2 := by
        conv_lhs => rw [← hm2]
        exact Nat.add_lt_add_left hr2 _
      omega
    have hzero : k₂ - k₁ = 0 := by
      rcases Nat.eq_zero_or_pos (k₂ - k₁) with hz | hpos
      · exact hz
      · exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
    omega
  have hmaps : Set.MapsTo (fun k => k / p ^ 2) (S : Set ℕ)
      ((Finset.range (K / p ^ 2 + 1) : Finset ℕ) : Set ℕ) := by
    intro k hk
    have hkK : k ≤ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hkK)))
  calc S.card
      ≤ (Finset.range (K / p ^ 2 + 1)).card := Finset.card_le_card_of_injOn _ hmaps hinj
    _ = K / p ^ 2 + 1 := Finset.card_range _

private lemma sum_inv_sq_Icc_le (P0 R : ℕ) (hP0 : 1 ≤ P0) :
    ∑ m ∈ Finset.Icc (P0 + 1) R, (1 : ℚ) / (m : ℚ) ^ 2 ≤ (1 : ℚ) / (P0 : ℚ) := by
  have htele : ∀ N : ℕ,
      ∑ m ∈ Finset.Icc (P0 + 1) (P0 + N),
        ((1 : ℚ) / ((m - 1 : ℕ) : ℚ) - (1 : ℚ) / (m : ℚ)) =
      (1 : ℚ) / (P0 : ℚ) - (1 : ℚ) / ((P0 + N : ℕ) : ℚ) := by
    intro N
    induction N with
    | zero =>
      simp
    | succ d ih =>
      have hIcc : Finset.Icc (P0 + 1) (P0 + (d + 1)) =
          insert (P0 + d + 1) (Finset.Icc (P0 + 1) (P0 + d)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      have hsub : P0 + d + 1 - 1 = P0 + d := by omega
      rw [hsub]
      have hcast : ((P0 + (d + 1) : ℕ) : ℚ) = ((P0 + d + 1 : ℕ) : ℚ) := by
        norm_cast
      rw [hcast]
      ring
  by_cases hR : R ≤ P0
  · have hemp : Finset.Icc (P0 + 1) R = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity
  · have hle_step : ∑ m ∈ Finset.Icc (P0 + 1) R, (1 : ℚ) / (m : ℚ) ^ 2 ≤
        ∑ m ∈ Finset.Icc (P0 + 1) R,
          ((1 : ℚ) / ((m - 1 : ℕ) : ℚ) - (1 : ℚ) / (m : ℚ)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm2 : 2 ≤ m := by
        have := (Finset.mem_Icc.mp hm).1
        omega
      have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
      have hm1_pos : (0 : ℚ) < ((m - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < m - 1)
      have hm1_cast : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hm1_cast] at hm1_pos ⊢
      rw [div_sub_div _ _ (ne_of_gt hm1_pos) (ne_of_gt hm_pos)]
      rw [div_le_div_iff₀ (pow_pos hm_pos 2) (mul_pos hm1_pos hm_pos)]
      nlinarith
    have hRN : R = P0 + (R - P0) := by omega
    calc ∑ m ∈ Finset.Icc (P0 + 1) R, (1 : ℚ) / (m : ℚ) ^ 2
        ≤ ∑ m ∈ Finset.Icc (P0 + 1) R,
            ((1 : ℚ) / ((m - 1 : ℕ) : ℚ) - (1 : ℚ) / (m : ℚ)) := hle_step
      _ = (1 : ℚ) / (P0 : ℚ) - (1 : ℚ) / (R : ℚ) := by
          conv_lhs => rw [hRN]
          rw [htele (R - P0), ← hRN]
      _ ≤ (1 : ℚ) / (P0 : ℚ) := by
          have : (0 : ℚ) ≤ (1 : ℚ) / (R : ℚ) := by positivity
          linarith

/--
Elementary sieve theory implies that the set of squarefree numbers has the translation property
(as remarked on erdosproblems.com).
-/
theorem erdos_675.variants.squarefree : HasTranslationProperty {m : ℕ | Squarefree m} := by
  intro n
  set P0 : ℕ := 2 * n + 2
  set M : ℕ := smallPrimeSqProd P0
  have hM_pos : 0 < M := smallPrimeSqProd_pos P0
  set K : ℕ := 8 * n ^ 2 * M + 8 * n ^ 3 + 4
  have hK_pos : 0 < K := by positivity
  set R : ℕ := Nat.sqrt (n + K * M)
  let badPair (a p : ℕ) : Finset ℕ := (Finset.Icc 1 K).filter (fun k => p ^ 2 ∣ a + k * M)
  let Bad : Finset ℕ :=
    (Finset.Icc 1 n).biUnion fun a =>
      ((Finset.Icc (P0 + 1) R).filter Nat.Prime).biUnion fun p => badPair a p
  have hBad_card_lt : Bad.card < K := by
    have hcard_le : Bad.card ≤
        ∑ a ∈ Finset.Icc 1 n, ∑ p ∈ (Finset.Icc (P0 + 1) R).filter Nat.Prime,
          (badPair a p).card := by
      refine Finset.card_biUnion_le.trans ?_
      exact Finset.sum_le_sum fun a _ => Finset.card_biUnion_le
    have hcard_q : (Bad.card : ℚ) ≤
        (n : ℚ) * ((K : ℚ) / (P0 : ℚ) + (R : ℚ)) := by
      have h1 : (Bad.card : ℚ) ≤
          ∑ a ∈ Finset.Icc 1 n, ∑ p ∈ (Finset.Icc (P0 + 1) R).filter Nat.Prime,
            ((badPair a p).card : ℚ) := by exact_mod_cast hcard_le
      have h2 : ∀ a ∈ Finset.Icc 1 n,
          ∑ p ∈ (Finset.Icc (P0 + 1) R).filter Nat.Prime, ((badPair a p).card : ℚ) ≤
          (K : ℚ) / (P0 : ℚ) + (R : ℚ) := by
        intro a _
        have hterm : ∀ p ∈ (Finset.Icc (P0 + 1) R).filter Nat.Prime,
            ((badPair a p).card : ℚ) ≤ (K : ℚ) / (p : ℚ) ^ 2 + 1 := by
          intro p hp
          have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
          have hp_gt : P0 < p := by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
            omega
          have hcop : Nat.Coprime (p ^ 2) M := coprime_sq_smallPrimeSqProd hp_pr hp_gt
          have hc := card_filter_sq_dvd_add_mul_le a M K p hp_pr.pos hcop
          have hcq : ((badPair a p).card : ℚ) ≤ (K / p ^ 2 : ℕ) + 1 := by exact_mod_cast hc
          have hdiv_le : ((K / p ^ 2 : ℕ) : ℚ) ≤ (K : ℚ) / (p : ℚ) ^ 2 := by
            rw [le_div_iff₀ (pow_pos (by exact_mod_cast hp_pr.pos : (0 : ℚ) < p) 2)]
            exact_mod_cast Nat.div_mul_le_self K (p ^ 2)
          linarith
        calc ∑ p ∈ (Finset.Icc (P0 + 1) R).filter Nat.Prime, ((badPair a p).card : ℚ)
            ≤ ∑ p ∈ (Finset.Icc (P0 + 1) R).filter Nat.Prime, ((K : ℚ) / (p : ℚ) ^ 2 + 1) :=
              Finset.sum_le_sum hterm
          _ ≤ ∑ m ∈ Finset.Icc (P0 + 1) R, ((K : ℚ) / (m : ℚ) ^ 2 + 1) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
              intro m _ _
              positivity
          _ = (K : ℚ) * (∑ m ∈ Finset.Icc (P0 + 1) R, (1 : ℚ) / (m : ℚ) ^ 2) +
              ((Finset.Icc (P0 + 1) R).card : ℚ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun m _ => ?_
              ring
          _ ≤ (K : ℚ) * ((1 : ℚ) / (P0 : ℚ)) + (R : ℚ) := by
              have hs := sum_inv_sq_Icc_le P0 R (by omega)
              have hcR : (Finset.Icc (P0 + 1) R).card ≤ R := by
                rw [Nat.card_Icc]
                omega
              have h1' : (K : ℚ) * (∑ m ∈ Finset.Icc (P0 + 1) R, (1 : ℚ) / (m : ℚ) ^ 2) ≤
                  (K : ℚ) * ((1 : ℚ) / (P0 : ℚ)) :=
                mul_le_mul_of_nonneg_left hs (by positivity)
              have h2' : ((Finset.Icc (P0 + 1) R).card : ℚ) ≤ (R : ℚ) := by exact_mod_cast hcR
              linarith
          _ = (K : ℚ) / (P0 : ℚ) + (R : ℚ) := by ring
      calc (Bad.card : ℚ)
          ≤ ∑ a ∈ Finset.Icc 1 n, ((K : ℚ) / (P0 : ℚ) + (R : ℚ)) :=
            h1.trans (Finset.sum_le_sum h2)
        _ = (n : ℚ) * ((K : ℚ) / (P0 : ℚ) + (R : ℚ)) := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
            have : n + 1 - 1 = n := by omega
            rw [this]
    have hpart1 : (n : ℚ) * ((K : ℚ) / (P0 : ℚ)) < (K : ℚ) / 2 := by
      have hP0_pos : (0 : ℚ) < (P0 : ℚ) := by exact_mod_cast (by omega : 0 < P0)
      have hK_q : (0 : ℚ) < (K : ℚ) := by exact_mod_cast hK_pos
      have h2n : (2 : ℚ) * (n : ℚ) < (P0 : ℚ) := by
        have : 2 * n < P0 := by omega
        exact_mod_cast this
      rw [mul_div_assoc', div_lt_div_iff₀ hP0_pos (by norm_num : (0 : ℚ) < 2)]
      nlinarith
    have hpart2 : (n : ℚ) * (R : ℚ) < (K : ℚ) / 2 := by
      have hR2 : R * R ≤ n + K * M := Nat.sqrt_le (n + K * M)
      have h4n2 : 4 * n ^ 2 * (R * R) < K * K := by
        have hle1 : 4 * n ^ 2 * (R * R) ≤ 4 * n ^ 2 * (n + K * M) :=
          Nat.mul_le_mul_left _ hR2
        have hlt2 : 4 * n ^ 2 * (n + K * M) < K * K := by
          have h1 : 8 * n ^ 2 * M ≤ K := by omega
          have h2 : 8 * n ^ 3 + 4 ≤ K := by omega
          have h3 : 4 * n ^ 2 * (K * M) ≤ (K / 2) * K := by
            have h2mul : 2 * (4 * n ^ 2 * M) = 8 * n ^ 2 * M := by ring
            have : 4 * n ^ 2 * M ≤ K / 2 := by omega
            calc 4 * n ^ 2 * (K * M) = (4 * n ^ 2 * M) * K := by ring
              _ ≤ (K / 2) * K := Nat.mul_le_mul_right K this
          have h4 : 4 * n ^ 2 * n < (K - K / 2) * K := by
            have hK2 : 2 ≤ K - K / 2 := by omega
            have h4n3 : 4 * n ^ 3 < K := by omega
            calc 4 * n ^ 2 * n = 4 * n ^ 3 := by ring
              _ < 1 * K := by omega
              _ ≤ (K - K / 2) * K := Nat.mul_le_mul_right K (by omega)
          have hsum : (K / 2) * K + (K - K / 2) * K = K * K := by
            rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.div_le_self K 2)]
          calc 4 * n ^ 2 * (n + K * M) = 4 * n ^ 2 * n + 4 * n ^ 2 * (K * M) := by ring
            _ < (K - K / 2) * K + (K / 2) * K := by omega
            _ = K * K := by rw [add_comm, hsum]
        exact lt_of_le_of_lt hle1 hlt2
      have h2nR : 2 * n * R < K := by
        nlinarith [show (2 * n * R) * (2 * n * R) = 4 * n ^ 2 * (R * R) by ring]
      have h2nR_q : (2 : ℚ) * (n : ℚ) * (R : ℚ) < (K : ℚ) := by exact_mod_cast h2nR
      linarith
    have hBad_q : (Bad.card : ℚ) < (K : ℚ) := by
      have : (n : ℚ) * ((K : ℚ) / (P0 : ℚ) + (R : ℚ)) =
          (n : ℚ) * ((K : ℚ) / (P0 : ℚ)) + (n : ℚ) * (R : ℚ) := by ring
      linarith
    exact_mod_cast hBad_q
  have hgood_nonempty : ((Finset.Icc 1 K) \ Bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.Icc 1 K ⊆ Bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    omega
  obtain ⟨k, hk⟩ := hgood_nonempty
  have hk_Icc : k ∈ Finset.Icc 1 K := (Finset.mem_sdiff.mp hk).1
  have hk_not_Bad : k ∉ Bad := (Finset.mem_sdiff.mp hk).2
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_Icc).1
  have hkK : k ≤ K := (Finset.mem_Icc.mp hk_Icc).2
  refine ⟨k * M, Nat.mul_pos (by omega) hM_pos, fun a ha1 han => ?_⟩
  constructor
  · intro ha_sf
    by_contra hnot_sf
    have hpos : a + k * M ≠ 0 := by omega
    obtain ⟨p, hp_pr, hp_dvd⟩ := exists_prime_sq_dvd_of_not_squarefree hpos hnot_sf
    by_cases hple : p ≤ P0
    · have hpM : p ^ 2 ∣ M := sq_dvd_smallPrimeSqProd hp_pr hple
      have hpkM : p ^ 2 ∣ k * M := dvd_mul_of_dvd_right hpM k
      have hpa : p ^ 2 ∣ a := (Nat.dvd_add_left hpkM).mp hp_dvd
      exact not_squarefree_of_prime_sq_dvd hp_pr hpa ha_sf
    · have hp_gt : P0 < p := by omega
      have hp_le_R : p ≤ R := by
        have hp2_le : p ^ 2 ≤ a + k * M := Nat.le_of_dvd (by omega) hp_dvd
        have hle_tot : p * p ≤ n + K * M := by
          have : k * M ≤ K * M := Nat.mul_le_mul_right M hkK
          nlinarith [sq p]
        exact Nat.le_sqrt.mpr hle_tot
      apply hk_not_Bad
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha1, han⟩, ?_⟩
      refine Finset.mem_biUnion.mpr
        ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp_le_R⟩, hp_pr⟩, ?_⟩
      exact Finset.mem_filter.mpr ⟨hk_Icc, hp_dvd⟩
  · intro hat_sf
    by_contra hnot_sf
    obtain ⟨p, hp_pr, hp_dvd⟩ := exists_prime_sq_dvd_of_not_squarefree (by omega) hnot_sf
    have hp_le_a : p ≤ a := by
      have hp2 : p ^ 2 ≤ a := Nat.le_of_dvd (by omega) hp_dvd
      nlinarith [hp_pr.two_le, sq p]
    have hp_le_P0 : p ≤ P0 := by omega
    have hpM : p ^ 2 ∣ M := sq_dvd_smallPrimeSqProd hp_pr hp_le_P0
    have hpat : p ^ 2 ∣ a + k * M := dvd_add hp_dvd (dvd_mul_of_dvd_right hpM k)
    exact not_squarefree_of_prime_sq_dvd hp_pr hpat hat_sf

end Erdos675
