/-
-/

-- gives `ℝ`
import Mathlib.Basic.Real.Basic

-- defines `⌈·⌉₊`
import Mathlib.Algebra.Order.Floor.Defs

-- implements `⌈·⌉₊` for `ℝ`
import Mathlib.Algebra.Order.Archimedean.Real.Basic

#check (↑·   : ℕ → ℝ)
#check (⌈·⌉₊ : ℝ → ℕ)
#check Nat.le_ceil
#check lt_add_one
#check LE.le.trans_lt

#check Nat.cast_add
#check Eq.symm
#check Eq.mp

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
    let step0 :    x        ≤ ↑⌈x⌉₊     := Nat.le_ceil x
    let step1 : (↑⌈x⌉₊ : ℝ) < ↑⌈x⌉₊ + 1 := lt_add_one (↑⌈x⌉₊ : ℝ)
    let step2 :    x        < ↑⌈x⌉₊ + 1 := LE.le.trans_lt step0 step1
    --
    let cast0 :      ↑(⌈x⌉₊ + 1)  =     (↑ ⌈x⌉₊ : ℝ) + 1   := Nat.cast_add ⌈x⌉₊ 1
    let cast1 : (x < ↑(⌈x⌉₊ + 1)) = (x < ↑ ⌈x⌉₊      + 1 ) := congrArg (fun r => x < r) cast0
    let cast2 : (x < ↑ ⌈x⌉₊ + 1 ) = (x < ↑(⌈x⌉₊      + 1)) := Eq.symm cast1
    let cast3 :  x < ↑ ⌈x⌉₊ + 1   →  x < ↑(⌈x⌉₊      + 1)  := Eq.mp cast2
    --
    (cast3 step2 : x < ↑n)
  --
  .intro n pn

theorem OneOverNLimZero
  (sequence : ℕ → ℝ)
  (definition_of_sequence : ∀ n, sequence n = 1 / n)
  : SequenceLimit sequence 0 :=
  --
  let goalCast0_0 :                      SequenceLimit sequence 0 = ∀ ε > 0, ∃ N, ∀ n ≥ N, |sequence n - 0| < ε := Eq.refl _
  let goalCast0_1 : (∀ ε > 0, ∃ N, ∀ n ≥ N, |sequence n - 0| < ε) = SequenceLimit sequence 0                    := Eq.symm goalCast0_0
  let goalCast0   : (∀ ε > 0, ∃ N, ∀ n ≥ N, |sequence n - 0| < ε) → SequenceLimit sequence 0                    := Eq.mp goalCast0_1
  --
  goalCast0 (
    --
    fun ε ε_gt_0 =>
    --
    let ⟨N, recip_ε_lt_N⟩ := ArchimedeanPrinciple (1 / ε)
    let pN
      : ∀ (n : ℕ), N ≤ n → |sequence n - 0| < ε :=
      --
      fun n n_le_N =>
      --
      let goalCast1_0 :    (|sequence n - 0| < ε) = (|(1 / (n : ℝ)) - 0| < ε) := congrArg (|· - 0| < ε) (definition_of_sequence n)
      let goalCast1_1 : (|(1 / (n : ℝ)) - 0| < ε) = (|sequence n    - 0| < ε) := Eq.symm goalCast1_0
      let goalCast1   : (|(1 / (n : ℝ)) - 0| < ε) → (|sequence n    - 0| < ε) := Eq.mp goalCast1_1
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
          let lemma0 : (↑N : ℝ) ≤ (↑n : ℝ) := Iff.mpr Nat.cast_le n_le_N
          let lemma1 :    1 / ε <   n      := LT.lt.trans_le recip_ε_lt_N lemma0
          let lemma2 :        0 < 1 / ε    := Iff.mpr one_div_pos ε_gt_0
          let lemma3 :        0 < (↑n : ℝ) := LT.lt.trans lemma2 lemma1
          --
          let lemma4 : 1 / ε < (↑n : ℝ) ↔ 1 / (↑n : ℝ) < ε := one_div_lt ε_gt_0 lemma3
          --
          let lemma5 : 1 / (↑n : ℝ) < ε            := Iff.mp lemma4 lemma1
          let lemma6 :            0 < 1 / (↑n : ℝ) := Iff.mpr one_div_pos lemma3
          --
          let lemma7 : |1 / (↑n : ℝ)| = 1 / (↑n : ℝ) := abs_of_pos lemma6
          --
          let goalCast3_0 : (|1 / (↑n : ℝ)| < ε) =  (1 / (↑n : ℝ) < ε)  := congrArg (· < ε) lemma7
          let goalCast3_1 : ( 1 / (↑n : ℝ)  < ε) = (|1 / (↑n : ℝ)| < ε) := Eq.symm goalCast3_0
          let goalCast3   : ( 1 / (↑n : ℝ)  < ε) → (|1 / (↑n : ℝ)| < ε) := Eq.mp goalCast3_1
          --
          goalCast3 lemma5
        )
      )
    .intro N pN
  )
