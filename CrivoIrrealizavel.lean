/-
# Irrealizabilidade em Dimensão Finita e Realização Mínima do Crivo de Eratóstenes (30/11/2026)

Formalização em Lean 4 (zero `sorry`, axiomas padrão) dos teoremas de Teoria de Controle
e Realização Mínima do Projeto Eratóstenes (`CLAIMS.md`, 17/07/2026):

  1. `factorial_gap_composites` : para `n ≥ 2` e `2 ≤ k ≤ n`, `n! + k` é composto.
  2. `primality_not_eventually_periodic` : o indicador de primalidade não é eventualmente periódico.
  3. `finite_state_output_eventually_periodic` : toda órbita autônoma em espaço de estados finito
     tem saída eventualmente periódica (pelo princípio da casa dos pombos).
  4. `no_finite_state_realization_of_primality` : nenhuma máquina de estados finita realiza o
     indicador de primalidade.
  5. `rotor_dead_time_below` & `rotor_dead_time_exact` : remover o rotor de um primo `p` não
     altera nenhum `n < p²` e falha exatamente em `n = p²`.
  6. `minimal_sieve_indices_unique` : na classe de bancos de divisores `I ⊆ ℕ_{≥2}` operando
     até `√n`, o conjunto dos primos funciona e está contido em TODO banco válido (unicidade).
  7. `repunit_mod_prime_sub_one` & `repunit_mod_prime` : a recorrência `x(n+1) = p·x(n) + 1`
     (`A = diag(p)`) satisfaz `x(n) ≡ n (mod p - 1)` e `x(n) ≡ 1 (mod p)` para `n ≥ 1`.

COMO COMPILAR:
  a partir de `L:\Todos Desktop\D278 a 288\D296b\D299\chen_theorem\formal`:
    lake env lean C:/Users/Leo/Desktop/rieman/costura_adelica/CrivoIrrealizavel.lean
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

namespace CosturaAdelica.CrivoIrrealizavel

/-! ### 1. Irrealizabilidade em dimensão finita -/

/-- **Lema 1 (Gaps fatoriais):** para `n ≥ 2` e `2 ≤ k ≤ n`, `n! + k` não é primo. -/
theorem factorial_gap_composites {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    ¬ Nat.Prime (Nat.factorial n + k) := by
  intro hp
  have hdvd_fact : k ∣ Nat.factorial n := Nat.dvd_factorial (by omega) hkn
  have hdvd_sum : k ∣ Nat.factorial n + k := dvd_add hdvd_fact (dvd_refl k)
  rcases hp.eq_one_or_self_of_dvd k hdvd_sum with hk1 | hks
  · omega
  · have hpos : 0 < Nat.factorial n := Nat.factorial_pos n
    omega

/-- **Teorema 2:** O indicador de primalidade não é eventualmente periódico. -/
theorem primality_not_eventually_periodic :
    ¬ ∃ (N T : ℕ), 0 < T ∧ ∀ n ≥ N, (Nat.Prime (n + T) ↔ Nat.Prime n) := by
  rintro ⟨N, T, hT, hper⟩
  -- Por indução, `Nat.Prime (n + m * T) ↔ Nat.Prime n` para todo `n ≥ N` e `m : ℕ`
  have hper_mul : ∀ m n, N ≤ n → (Nat.Prime (n + m * T) ↔ Nat.Prime n) := by
    intro m
    induction m with
    | zero => intro n _; simp
    | succ m ih =>
      intro n hn
      have h1 : n + (m + 1) * T = (n + m * T) + T := by ring
      rw [h1, hper (n + m * T) (by omega), ih n hn]
  -- Escolha um primo `p ≥ N` (infinitude dos primos de Euclides)
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes N
  -- Em qualquer bloco consecutivo de comprimento `T` acima de `N`, existe pelo menos um primo!
  -- Tomamos o bloco de `T` compostos consecutivos `(M! + 2), ..., (M! + T + 1)` com `M = max (T + 1) (N + p)`
  set M : ℕ := max (T + 1) (N + p)
  have hM_ge : T + 1 ≤ M := le_max_left _ _
  have hfact_ge : p ≤ Nat.factorial M := by
    have : M ≤ Nat.factorial M := Nat.self_le_factorial M
    have : p ≤ M := le_trans (by omega) (le_max_right (T + 1) (N + p))
    omega
  -- Escolha `m` tal que `p + m * T ∈ [M! + 2, M! + T + 1]`
  set base : ℕ := Nat.factorial M + 2
  have hbase_ge : p ≤ base := by omega
  set m : ℕ := (base - p + T - 1) / T
  have hdiv : T * m + (base - p + T - 1) % T = base - p + T - 1 := Nat.div_add_mod _ T
  have hmod : (base - p + T - 1) % T < T := Nat.mod_lt _ hT
  have hcomm : T * m = m * T := Nat.mul_comm T m
  have hm_lo : base ≤ p + m * T := by omega
  have hm_hi : p + m * T ≤ Nat.factorial M + T + 1 := by omega
  set k : ℕ := p + m * T - Nat.factorial M
  have hk2 : 2 ≤ k := by omega
  have hkM : k ≤ M := by omega
  have heq : Nat.factorial M + k = p + m * T := by omega
  have hprime_pm : Nat.Prime (p + m * T) := (hper_mul m p hNp).2 hp
  rw [← heq] at hprime_pm
  exact factorial_gap_composites hk2 hkM hprime_pm

/-- **Teorema 3 (Pombal em autômatos finitos):** toda órbita `x(n+1) = f(x(n))` sobre um tipo
finito `S` gera saída `g(x(n))` eventualmente periódica. -/
theorem finite_state_output_eventually_periodic {S α : Type*} [Fintype S]
    (f : S → S) (g : S → α) (s₀ : S) :
    ∃ (N T : ℕ), 0 < T ∧ ∀ n ≥ N, g (f^[n + T] s₀) = g (f^[n] s₀) := by
  obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => f^[n] s₀)
  wlog hlt : i < j generalizing i j
  · exact this j i (Ne.symm hne) hij.symm (by omega)
  refine ⟨i, j - i, by omega, ?_⟩
  intro n hn
  have hshift : f^[n + (j - i)] s₀ = f^[n] s₀ := by
    have h1 : n + (j - i) = (n - i) + j := by omega
    have h2 : n = (n - i) + i := by omega
    rw [h1, Function.iterate_add_apply, ← hij, ← Function.iterate_add_apply, ← h2]
  rw [hshift]

/-- **Teorema 4 (Irrealizabilidade em Dimensão Finita):** nenhuma máquina de estados finita
autônoma realiza o indicador de primalidade. -/
theorem no_finite_state_realization_of_primality {S : Type*} [Fintype S]
    (f : S → S) (out : S → Bool) (s₀ : S) :
    ¬ (∀ n : ℕ, out (f^[n] s₀) = true ↔ Nat.Prime n) := by
  intro hreal
  obtain ⟨N, T, hT, hper⟩ := finite_state_output_eventually_periodic f out s₀
  apply primality_not_eventually_periodic
  refine ⟨N, T, hT, ?_⟩
  intro n hn
  rw [← hreal (n + T), ← hreal n, hper n hn]

/-! ### 2. Dead-time exato em `p²` e unicidade da realização mínima -/

/-- Um banco de divisores `I ⊆ ℕ` aprova `n` se nenhum `m ∈ I` com `m² ≤ n` divide `n`. -/
def aprovadoPor (I : Set ℕ) (n : ℕ) : Prop :=
  ∀ m ∈ I, m * m ≤ n → ¬ m ∣ n

/-- **Teorema 5 (Dead-time abaixo de `p²`):** remover o rotor de um primo `p` não altera
a aprovação de nenhum `n < p²`. -/
theorem rotor_dead_time_below {p n : ℕ} (hlt : n < p * p) :
    aprovadoPor {q | Nat.Prime q} n ↔ aprovadoPor ({q | Nat.Prime q} \ {p}) n := by
  constructor
  · intro h m hm hsq hdvd
    exact h m hm.1 hsq hdvd
  · intro h m hm hsq hdvd
    by_cases hmp : m = p
    · subst hmp; omega
    · exact h m ⟨hm, hmp⟩ hsq hdvd

/-- **Teorema 6 (Dead-time exato em `p²`):** remover o rotor de um primo `p` faz exatamente
`n = p²` escapar como falso-primo. -/
theorem rotor_dead_time_exact {p : ℕ} (hp : Nat.Prime p) :
    aprovadoPor ({q | Nat.Prime q} \ {p}) (p * p) ∧ ¬ aprovadoPor {q | Nat.Prime q} (p * p) := by
  constructor
  · intro q ⟨hq, hqne⟩ _ hdvd
    have hqp : q ∣ p := (hq.dvd_mul.mp hdvd).elim id id
    rcases hp.eq_one_or_self_of_dvd q hqp with rfl | rfl
    · exact hq.ne_one rfl
    · exact hqne rfl
  · intro h
    exact h p hp (le_refl _) (dvd_mul_left p p)

/-- **Teorema 7 (Unicidade da realização mínima):**
(a) O conjunto dos primos realiza exatamente a primalidade em `n ≥ 2`;
(b) Todo banco `I ⊆ ℕ_{≥2}` que realiza a primalidade contém TODOS os primos. -/
theorem minimal_sieve_indices_unique :
    (∀ n ≥ 2, aprovadoPor {q | Nat.Prime q} n ↔ Nat.Prime n) ∧
    (∀ I : Set ℕ, (∀ m ∈ I, 2 ≤ m) →
      (∀ n ≥ 2, aprovadoPor I n ↔ Nat.Prime n) →
      ∀ p : ℕ, Nat.Prime p → p ∈ I) := by
  constructor
  · intro n hn
    constructor
    · intro hap
      by_contra hnp
      obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      -- Escolhemos o menor fator primo `minFac n`, cujo quadrado é `≤ n`
      have hmf_prime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmf_sq : n.minFac * n.minFac ≤ n := by
        have hq_pos : 0 < n / n.minFac := Nat.div_pos (Nat.le_of_dvd (by omega) hmf_dvd) hmf_prime.pos
        have hq_ne1 : n / n.minFac ≠ 1 := by
          intro h1
          have hmul := Nat.mul_div_cancel' hmf_dvd
          rw [h1, mul_one] at hmul
          exact hnp (hmul ▸ hmf_prime)
        have hle : n.minFac ≤ n / n.minFac :=
          Nat.minFac_le_of_dvd (by omega) (Nat.div_dvd_of_dvd hmf_dvd)
        calc n.minFac * n.minFac ≤ n.minFac * (n / n.minFac) := Nat.mul_le_mul_left _ hle
          _ = n := Nat.mul_div_cancel' hmf_dvd
      exact hap n.minFac hmf_prime hmf_sq hmf_dvd
    · intro hp q hq hsq hdvd
      rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl
      · exact hq.ne_one rfl
      · nlinarith [hq.two_le]
  · intro I hI2 hreal p hp
    have hnotp : ¬ Nat.Prime (p * p) := Nat.not_prime_mul hp.one_lt.ne' hp.one_lt.ne'
    have hnotap : ¬ aprovadoPor I (p * p) := by
      rw [hreal (p * p) (by nlinarith [hp.two_le])]
      exact hnotp
    unfold aprovadoPor at hnotap
    push Not at hnotap
    obtain ⟨m, hmI, hmsq, hmdvd⟩ := hnotap
    have hm2 : 2 ≤ m := hI2 m hmI
    have hm_le : m ≤ p := by nlinarith
    have hm_dvd_p : m ∣ p := by
      -- Como `m ∣ p²` e `2 ≤ m ≤ p` com `p` primo, `m = p`!
      rw [← sq] at hmdvd
      rw [Nat.dvd_prime_pow hp] at hmdvd
      rcases hmdvd with ⟨i, hi, rfl⟩
      have hi1 : i = 1 := by
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · simp at hm2
        · rfl
        · nlinarith [hp.two_le]
      simp [hi1]
    rcases hp.eq_one_or_self_of_dvd m hm_dvd_p with rfl | rfl
    · omega
    · exact hmI

/-! ### 3. Dicotomia das moradas: `A = diag(p)` computa `mod (p - 1)`, nunca `mod p` -/

/-- Recorrência linear escalar `x(0) = 0`, `x(n + 1) = p · x(n) + 1` (repunit na base `p`). -/
def repunit (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => p * repunit p n + 1

/-- **Teorema 8:** `x(n) ≡ n (mod p - 1)` para todo `p ≥ 2` e `n : ℕ`. -/
theorem repunit_mod_prime_sub_one {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    repunit p n ≡ n [MOD p - 1] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold repunit
    have hp1 : p ≡ 1 [MOD p - 1] := by
      have : p = (p - 1) + 1 := by omega
      conv_lhs => rw [this]
      exact Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.2 (dvd_refl (p - 1)))
    have hmul : p * repunit p n ≡ 1 * n [MOD p - 1] := hp1.mul ih
    rw [one_mul] at hmul
    exact hmul.add_right 1

/-- **Teorema 9:** Para `n ≥ 1`, `x(n) ≡ 1 (mod p)` constante (zero informação sobre `p ∣ n`). -/
theorem repunit_mod_prime (p : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    repunit p n % p = 1 % p := by
  rcases n with _ | k
  · omega
  · simp [repunit]

#print axioms factorial_gap_composites
#print axioms primality_not_eventually_periodic
#print axioms finite_state_output_eventually_periodic
#print axioms no_finite_state_realization_of_primality
#print axioms rotor_dead_time_below
#print axioms rotor_dead_time_exact
#print axioms minimal_sieve_indices_unique
#print axioms repunit_mod_prime_sub_one
#print axioms repunit_mod_prime

end CosturaAdelica.CrivoIrrealizavel
