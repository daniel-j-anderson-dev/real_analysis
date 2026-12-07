/-
-/

-- gives `ℝ`
import Mathlib.Basic.Real.Basic

-- defines `⌈·⌉₊`
import Mathlib.Algebra.Order.Floor.Defs

-- implements `⌈·⌉₊` for `ℝ`
import Mathlib.Algebra.Order.Archimedean.Real.Basic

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
#check (· + · : ℕ → ℕ → ℕ)
#check (· / · : ℝ → ℝ → ℝ)

#check (Nat.le_ceil    : ∀ (a : ℝ) , a ≤ ↑⌈a⌉₊)
#check (lt_add_one     : ∀ (a : ℝ) , a < a + 1)
#check (LE.le.trans_lt : ∀ {a b c : ℝ}, a ≤ b → b < c → a < c)
#check (LT.lt.trans_le : ∀ {a b c : ℝ}, a < b → b ≤ c → a < c)
#check (LT.lt.trans_le : ∀ {a b c : ℝ}, a < b → b ≤ c → a < c)
#check (LT.lt.trans    : ∀ {a b c : ℝ}, a < b → b < c → a < c)

#check (Nat.cast_add        : ∀ (m n : ℕ), (↑(m + n) : ℝ) = (↑m : ℝ) + (↑n : ℝ))
#check (fun _ => abs_of_pos : ∀ (z : ℝ),   0 < z → |z| = z)
#check (Eq.symm             : ∀ {a b : ℝ}, a = b → b = a)
#check (@Eq.mp _ _ _ : ℝ → ℝ)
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
    let goalCast0_0 :      ↑(⌈x⌉₊ + 1)  =     (↑ ⌈x⌉₊ : ℝ) + 1   := Nat.cast_add ⌈x⌉₊ 1
    let goalCast0_1 : (x < ↑(⌈x⌉₊ + 1)) = (x < ↑ ⌈x⌉₊      + 1 ) := congrArg (fun r => x < r) goalCast0_0
    let goalCast0_2 : (x < ↑ ⌈x⌉₊ + 1 ) = (x < ↑(⌈x⌉₊      + 1)) := Eq.symm goalCast0_1
    let goalCast0 :  x < ↑ ⌈x⌉₊ + 1   →  x < ↑(⌈x⌉₊      + 1)  := Eq.mp goalCast0_2
    --
    goalCast0 lemma3
  --
  .intro n pn

theorem OneOverNLimZero
  (a : ℕ → ℝ)
  (a_n_eq_one_div_n : ∀ n, a n = 1 / n)
  : SequenceLimit a 0 :=
  --
  let goalCast0_0 :                      SequenceLimit a 0 = ∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - 0| < ε := Eq.refl _
  let goalCast0_1 : (∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - 0| < ε) = SequenceLimit a 0                    := Eq.symm goalCast0_0
  let goalCast0   : (∀ ε > 0, ∃ N, ∀ n ≥ N, |a n - 0| < ε) → SequenceLimit a 0                    := Eq.mp goalCast0_1
  --
  goalCast0 (
    --
    fun ε ε_gt_0 =>
    --
    let ⟨N, one_div_ε_lt_N⟩ := ArchimedeanPrinciple (1 / ε)
    let pN
      : ∀ (n : ℕ), N ≤ n → |a n - 0| < ε :=
      --
      fun n n_le_N =>
      --
      let goalCast1_0 :           (|a n - 0| < ε) = (|(1 / (n : ℝ)) - 0| < ε) := congrArg (|· - 0| < ε) (a_n_eq_one_div_n n)
      let goalCast1_1 : (|(1 / (n : ℝ)) - 0| < ε) =           (|a n - 0| < ε) := Eq.symm goalCast1_0
      let goalCast1   : (|(1 / (n : ℝ)) - 0| < ε) →           (|a n - 0| < ε) := Eq.mp goalCast1_1
      --
      goalCast1 (
        --
        let goalCast2_1 :   1 /  ↑n      - 0       =   1 / (↑n : ℝ)           := sub_zero (1 / (↑n : ℝ))
        let goalCast2_2 :  |1 / (↑n : ℝ) - 0|      =  |1 / (↑n : ℝ)|          := congrArg (|·|) goalCast2_1
        let goalCast2_3 : (|1 / (↑n : ℝ) - 0| < ε) = (|1 / (↑n : ℝ)|     < ε) := congrArg (· < ε) goalCast2_2
        let goalCast2_4 : (|1 / (↑n : ℝ)|     < ε) = (|1 / (↑n : ℝ) - 0| < ε) := Eq.symm goalCast2_3
        let goalCast2   : (|1 / (↑n : ℝ)|     < ε) → (|1 / (↑n : ℝ) - 0| < ε) := Eq.mp goalCast2_4
        --
        goalCast2 (
          --
          -- both the final proof `lemma5` and the final goal cast `goalCast3` depend on these lemmas
          let lemma0 : (↑N : ℝ) ≤ (↑n : ℝ) := Iff.mpr Nat.cast_le n_le_N
          let lemma1 :    1 / ε <   n      := LT.lt.trans_le one_div_ε_lt_N lemma0
          let lemma2 :        0 < 1 / ε    := Iff.mpr one_div_pos ε_gt_0
          let lemma3 :        0 < (↑n : ℝ) := LT.lt.trans lemma2 lemma1
          --
          let lemma4 : 1 / ε < (↑n : ℝ) ↔ 1 / (↑n : ℝ) < ε := one_div_lt ε_gt_0 lemma3
          let lemma5 : 1 / (↑n : ℝ) < ε := Iff.mp lemma4 lemma1
          --
          let goalCast3_0 : 0 < 1 / (↑n : ℝ) := Iff.mpr one_div_pos lemma3
          let goalCast3_1 :  |1 / (↑n : ℝ)|      =   1 / (↑n : ℝ)       := abs_of_pos goalCast3_0
          let goalCast3_2 : (|1 / (↑n : ℝ)| < ε) =  (1 / (↑n : ℝ) < ε)  := congrArg (· < ε) goalCast3_1
          let goalCast3_3 : ( 1 / (↑n : ℝ)  < ε) = (|1 / (↑n : ℝ)| < ε) := Eq.symm goalCast3_2
          let goalCast3   : ( 1 / (↑n : ℝ)  < ε) → (|1 / (↑n : ℝ)| < ε) := Eq.mp goalCast3_3
          --
          let _ := ()
          goalCast3 lemma5
        )
      )
    .intro N pN
  )
