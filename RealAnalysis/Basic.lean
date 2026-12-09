/-
-/

-- gives `ℝ`
import Mathlib.Basic.Real.Basic

-- defines `⌈·⌉₊`
import Mathlib.Algebra.Order.Floor.Defs

-- implements `⌈·⌉₊` for `ℝ`
import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Tactic.Bound

#check (↑·    : ℕ → ℝ)
#check (⌈·⌉₊  : ℝ → ℕ)
#check (|·|   : ℝ → ℝ)
#check (· < · : ℝ → ℝ → Prop)
#check (· ≤ · : ℝ → ℝ → Prop)
#check (· > · : ℝ → ℝ → Prop)
#check (· ≥ · : ℝ → ℝ → Prop)
#check (· = · : ℝ → ℝ → Prop)
#check (· - · : ℝ → ℝ → ℝ)
#check (· + · : ℝ → ℝ → ℝ)
#check (· / · : ℝ → ℝ → ℝ)

#check (Nat.le_ceil    : ∀ (a : ℝ) , a ≤ ↑⌈a⌉₊)
#check (lt_add_one     : ∀ (a : ℝ) , a < a + 1)
#check (LE.le.trans_lt : ∀ {a b c : ℝ}, a ≤ b → b < c → a < c)
#check (LT.lt.trans_le : ∀ {a b c : ℝ}, a < b → b ≤ c → a < c)
#check (LT.lt.trans    : ∀ {a b c : ℝ}, a < b → b < c → a < c)

#check (Nat.cast_add        : ∀ (m n : ℕ)  , (↑(m + n) : ℝ) = (↑m : ℝ) + (↑n : ℝ))
#check (fun _ => abs_of_pos : ∀ (z : ℝ)    , 0 < z → |z| = z)
#check (Eq.symm             : ∀ {a b : ℝ}  , a = b → b = a)
#check (@Eq.mp ℝ ℝ          : ∀ (_ : _ = _), ℝ → ℝ)
#check congrArg

#check one_div_pos
#check one_div_lt
#check Iff.mp
#check Iff.mpr

def SequenceLimit
  (a : ℕ → ℝ)
  (L : ℝ)
  : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - L| < ε

theorem ArchimedeanPrinciple
  (x : ℝ)
  : ∃ n : ℕ, x < ↑n :=
  --
  let n
    : ℕ :=
    ⌈x⌉₊ + 1
  --
  let pn
    : x < ↑n :=
    let lemma0 :    x        ≤ ↑⌈x⌉₊     := Nat.le_ceil x
    let lemma1 : (↑⌈x⌉₊ : ℝ) < ↑⌈x⌉₊ + 1 := lt_add_one (↑⌈x⌉₊ : ℝ)
    let lemma3 :    x        < ↑⌈x⌉₊ + 1 := LE.le.trans_lt lemma0 lemma1
    --
    let goalCast0_0 :      (↑(⌈x⌉₊      + 1) : ℝ)  =      (↑ ⌈x⌉₊ : ℝ) + 1       := Nat.cast_add ⌈x⌉₊ 1
    let goalCast0_1 : (x < (↑(⌈x⌉₊      + 1) : ℝ)) = (x < (↑ ⌈x⌉₊ : ℝ) + 1 )     := congrArg (fun r => x < r) goalCast0_0
    let goalCast0   :  x < (↑ ⌈x⌉₊ : ℝ) + 1        →  x < (↑(⌈x⌉₊      + 1) : ℝ) := Eq.mpr goalCast0_1
    --
    goalCast0 lemma3
  --
  .intro n pn

theorem ArchimedeanPrinciple_recip
  (ε : ℝ)
  : ∃ n : ℕ, 1 / ε < ↑n :=
  ArchimedeanPrinciple (1 / ε)

theorem OneOverNLimZero
  (a : ℕ → ℝ)
  (a_n_eq_one_div_n : ∀ n, a n = 1 / n)
  : SequenceLimit a 0 :=
  --
  let goalCast0_0 : SequenceLimit a 0 = ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - 0| < ε   := Eq.refl _
  let goalCast0   : (∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - 0| < ε) → SequenceLimit a 0 := Eq.mpr goalCast0_0
  --
  goalCast0 (
    --
    fun ε ε_gt_0 =>
    --
    let ⟨N, one_div_ε_lt_N⟩ := ArchimedeanPrinciple (1 / ε)
    let pN :=
      --
      fun n n_le_N =>
      --
      let goalCast1_0 :            (|a n - 0| < ε) = (|(1 / (↑n : ℝ)) - 0| < ε) := congrArg (|· - 0| < ε) (a_n_eq_one_div_n n)
      let goalCast1   : (|(1 / (↑n : ℝ)) - 0| < ε) →            (|a n - 0| < ε) := Eq.mpr goalCast1_0
      --
      goalCast1 (
        --
        let goalCast2_1 :   1 / (↑n : ℝ) - 0       =   1 / (↑n : ℝ)           := sub_zero _
        let goalCast2_2 : (|1 / (↑n : ℝ) - 0| < ε) = (|1 / (↑n : ℝ)|     < ε) := congrArg (|·| < ε) goalCast2_1
        let goalCast2   : (|1 / (↑n : ℝ)|     < ε) → (|1 / (↑n : ℝ) - 0| < ε) := Eq.mpr goalCast2_2
        --
        goalCast2 (
          --
          let lemma0 :     (↑N : ℝ) ≤ (↑n : ℝ)                    := Iff.mpr        Nat.cast_le    n_le_N
          let lemma1 :        1 / ε < (↑n : ℝ)                    := LT.lt.trans_le one_div_ε_lt_N lemma0
          let lemma2 :            0 < 1 / ε                       := Iff.mpr        one_div_pos    ε_gt_0
          let lemma3 :            0 < (↑n : ℝ)                    := LT.lt.trans    lemma2         lemma1
          let lemma4 :        1 / ε < (↑n : ℝ) ↔ 1 / (↑n : ℝ) < ε := one_div_lt     ε_gt_0         lemma3
          let lemma5 : 1 / (↑n : ℝ) < ε                           := Iff.mp         lemma4         lemma1
          --
          let goalCast3_0 :  0 < 1 / (↑n : ℝ) := Iff.mpr one_div_pos lemma3
          let goalCast3_1 :  |1 / (↑n : ℝ)|      =   1 / (↑n : ℝ)       := abs_of_pos goalCast3_0
          let goalCast3_2 : (|1 / (↑n : ℝ)| < ε) =  (1 / (↑n : ℝ) < ε)  := congrArg (· < ε) goalCast3_1
          let goalCast3   : ( 1 / (↑n : ℝ)  < ε) → (|1 / (↑n : ℝ)| < ε) := Eq.mpr goalCast3_2
          --
          goalCast3 lemma5
        )
      )
    .intro N pN
  )


theorem OneOverNLimZero'
  (a : ℕ → ℝ)
  (a_n_eq_one_div_n : ∀ n, a n = 1 / n)
  : SequenceLimit a 0 :=
  by
  --
  change ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - 0| < ε
  intro ε ε_gt_zero
  choose N one_div_ε_lt_N using ArchimedeanPrinciple (1 / ε)
  use N
  intro n n_ge_N
  --
  have N_le_n            : (↑N : ℝ) ≤ (↑n : ℝ)     := by exact_mod_cast n_ge_N
  have zero_le_one_div_ε :        0 ≤ 1 / ε        := by bound [ε_gt_zero]
  have one_div_ε_lt_n    :    1 / ε < (↑n : ℝ)     := by linarith [one_div_ε_lt_N, N_le_n]
  have zero_lt_n         :        0 < (↑n : ℝ)     := by linarith [zero_le_one_div_ε, one_div_ε_lt_n]
  have one_lt_n_mul_ε    :        1 < (↑n : ℝ) * ε := by field_simp at one_div_ε_lt_n; linarith [one_div_ε_lt_n]
  --
  rewrite [a_n_eq_one_div_n]
  norm_num
  field_simp
  --
  apply one_lt_n_mul_ε
