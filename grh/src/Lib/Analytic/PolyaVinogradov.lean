module

public import Aesop.Frontend.Tactic
public import Aesop.Main
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Std.Internal.Order.Automation
public import Std.Tactic.BVDecide.Normalize.Prop
public import Lib.Analytic.ZeroSymmetry
import TauCeti.NumberTheory.DirichletCharacter.PolyaVinogradov

/-!
# The Pólya–Vinogradov bound for initial intervals

For a non-principal character mod `q`, every partial sum of its values is at most
`√(8/3) √q (1 + log q)` in absolute value.

* `New.polya_vinogradov`: the Pólya–Vinogradov inequality.

## Relation to the literature

Known result: the Pólya–Vinogradov inequality for sums of a non-principal Dirichlet character. It is
proved here for initial intervals only, with the explicit bound `√(8/3) √q (1 + log q)`. The case of a
general character is reduced to the primitive character that induces it, using Tau Ceti's
inequality for induced characters and the prime-factor estimate below. Source:
Pólya 1918, Vinogradov 1918; Davenport, Multiplicative Number Theory; Montgomery–Vaughan Thm 9.18.
-/

@[expose] public section

open Complex Finset DirichletCharacter Real ZMod ArithmeticFunction Moebius NeZero Nat

namespace New

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

open scoped ArithmeticFunction.omega in
/-- The loss from inducing a character is at most `√(8/3) √r`. Only the primes 2 and 3
can contribute more than their square root to the factor `2 ^ ω r`. The case `r = 6`
attains equality. -/
lemma two_pow_cardDistinctFactors_le {r : ℕ} (hr : r ≠ 0) :
    (2 : ℝ) ^ ω r ≤ √(8 / 3) * √r := by
  let S := r.primeFactors
  have h_prod : (4 : ℝ) ^ S.card ≤
      (if 2 ∈ S then 2 else 1) * (if 3 ∈ S then 4 / 3 else 1) * ∏ p ∈ S, (p : ℝ) := by
    calc (4 : ℝ) ^ S.card = ∏ _p ∈ S, (4 : ℝ) := by simp
      _ ≤ ∏ p ∈ S, ((if p = 2 then (2 : ℝ) else 1) *
          (if p = 3 then (4 / 3 : ℝ) else 1) * p) := by
        apply Finset.prod_le_prod₀ (fun _ _ ↦ by norm_num)
        intro p hp
        have hp₂ := (Nat.prime_of_mem_primeFactors hp).two_le
        split_ifs with h₂ h₃ h₃
        · omega
        · norm_num [h₂]
        · norm_num [h₃]
        · simp only [one_mul]; exact_mod_cast (by omega : 4 ≤ p)
      _ = _ := by simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq']
  have h_rad : (∏ p ∈ S, (p : ℝ)) ≤ r := by
    dsimp only [S]
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hr) r.prod_primeFactors_dvd
  have h_const : (if 2 ∈ S then (2 : ℝ) else 1) * (if 3 ∈ S then 4 / 3 else 1) ≤ 8 / 3 := by
    split_ifs <;> norm_num
  have h_sq : ((2 : ℝ) ^ ω r) ^ 2 ≤ (8 / 3) * r := by
    calc ((2 : ℝ) ^ ω r) ^ 2 = (4 : ℝ) ^ S.card := by
          rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, ← pow_mul, mul_comm,
            pow_mul]; norm_num [S]
      _ ≤ _ := h_prod.trans (mul_le_mul h_const h_rad (by positivity) (by norm_num))
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 8 / 3)]
  exact (Real.le_sqrt (by positivity) (by positivity)).2 h_sq

open scoped ArithmeticFunction.omega in
/-- The **Pólya–Vinogradov inequality** for initial intervals: for a non-principal Dirichlet
character `χ` mod `q` one has `|∑_{1 ≤ v ≤ X} χ v| ≤ √(8/3) √q (1 + log q)` for all `X`. -/
theorem polya_vinogradov (hχ : χ ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ √(8 / 3) * √q * (1 + Real.log q) := by
  -- Apply Tau Ceti's bound for the primitive `ψ` mod `M` that induces `χ`.
  obtain ⟨M, hMq, ψ, _, hψ, h_ind⟩ := exists_isPrimitive_changeLevel_eq χ
  obtain ⟨r, hr⟩ := exists_eq_mul_right_of_dvd hMq
  have hψ₀ : ψ ≠ 1 := fun h ↦ hχ (by rw [← h_ind, h, changeLevel_one])
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hM_le : (M : ℝ) ≤ q := mod_cast le_of_dvd (NeZero.pos q) hMq
  have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr.symm.trans_ne (NeZero.ne q))
  have hqM : q / M = r := by rw [hr, Nat.mul_div_cancel_left _ (NeZero.pos M)]
  have hsq : √(q : ℝ) = √M * √r := by rw [hr, Nat.cast_mul, Real.sqrt_mul hM_pos.le]
  have h := norm_sum_Icc_changeLevel_le ψ hψ hψ₀ hMq X
  rw [hqM] at h
  have hM_one : 1 ≤ M := NeZero.pos M
  have hlog : Real.log M ≤ Real.log q := Real.log_le_log hM_pos hM_le
  have hlog₀ : 0 ≤ Real.log M := Real.log_nonneg (mod_cast hM_one)
  calc ‖∑ v ∈ Ioc 0 X, χ v‖
      = ‖∑ n ∈ Icc 1 X, changeLevel hMq ψ n‖ := by
        have h_Icc : Ioc 0 X = Icc 1 X := by ext; simp; omega
        simp [h_Icc, ← h_ind]
    _ ≤ 2 ^ ω r * (√M * (1 + Real.log M)) := h
    _ ≤ √(8 / 3) * √r * (√M * (1 + Real.log q)) :=
        mul_le_mul (two_pow_cardDistinctFactors_le hr0) (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _))
          (mul_nonneg (Real.sqrt_nonneg _) (by linarith)) (by positivity)
    _ = √(8 / 3) * √q * (1 + Real.log q) := by rw [hsq]; ring

end New
