import TokenSwap

open TokenSwap

/-- Multiplying the two per-reserve bounds: if each reserve grows at least as
    fast as total LP supply, the reserve product per squared supply grows. -/
theorem b001_mul_sq_le (a b a' b' t t' : Nat) (ha : a * t' ≤ a' * t) (hb : b * t' ≤ b' * t) :
    a * b * t' ^ 2 ≤ a' * b' * t ^ 2 := by
  have h := Nat.mul_le_mul ha hb
  grind

/-- Deposit coordinate: minting `L ≤ useA * T / A` LP tokens against `useA`
    added to reserve `A` keeps `A / T` from decreasing. -/
theorem b001_deposit_coord (A useA T L : Nat) (hA : 0 < A) (hL : L ≤ useA * T / A) :
    A * (T + L) ≤ (A + useA) * T := by
  have h1 : L * A ≤ useA * T := (Nat.le_div_iff_mul_le hA).1 hL
  grind

/-- Withdraw coordinate: burning `amount` of `T` total supply and paying out
    `amount * A / T` (rounded down) keeps `A / T` from decreasing. -/
theorem b001_withdraw_coord (A amount T out : Nat) (hamt : amount ≤ T)
    (hout : out = amount * A / T) (houtA : out ≤ A) :
    A * (T - amount) ≤ (A - out) * T := by
  have h1 : out * T ≤ amount * A := by
    rw [hout]; exact Nat.div_mul_le_self _ _
  obtain ⟨d, hd⟩ : ∃ d, T = amount + d := ⟨T - amount, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, A = out + e := ⟨A - out, by omega⟩
  subst hd; subst he
  simp only [Nat.add_sub_cancel_left]
  grind


/-- Rewriting a deposit coordinate bound into vault/owed form. -/
theorem b001_dep_conv (v o use S L M : Nat) (ho : o ≤ v)
    (hc : (v - o) * ((S + M) + L) ≤ ((v - o) + use) * (S + M)) :
    (v - o) * (S + L + M) ≤ (v + use - o) * (S + M) := by grind

/-- Rewriting a withdraw coordinate bound into vault/owed form. -/
theorem b001_wd_conv (v o out S amount M : Nat) (_ho : o ≤ v) (_hout : out ≤ v - o)
    (hamt : amount ≤ S)
    (hc : (v - o) * ((S + M) - amount) ≤ ((v - o) - out) * (S + M)) :
    (v - o) * (S - amount + M) ≤ (v - out - o) * (S + M) := by grind

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  have oA := hp.owedA_le
  have oB := hp.owedB_le
  have eA := hp.effectiveA_pos
  have eB := hp.effectiveB_pos
  simp only [Pool.effectiveA, Pool.effectiveB] at eA eB
  cases hs with
  | deposit w w' amountA amountB minimumLpOut h =>
    unfold depositLiquidity depositAndMint at h
    ok_facts h
    all_goals
      try subst pool'
      dsimp only [Pool.effectiveA, Pool.effectiveB]
      apply b001_mul_sq_le
      · first
        | (have hc := b001_deposit_coord (pool.vaultA - pool.owedA) amountA
              (pool.lpSupply + MINIMUM_LIQUIDITY)
              (min (amountA * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
                (amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA) *
                  (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)))
              eA (Nat.min_le_left _ _)
           exact b001_dep_conv _ _ _ _ _ _ oA hc)
        | (have hc := b001_deposit_coord (pool.vaultA - pool.owedA)
              (amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB))
              (pool.lpSupply + MINIMUM_LIQUIDITY)
              (min (amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB) *
                  (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
                (amountB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)))
              eA (Nat.min_le_left _ _)
           exact b001_dep_conv _ _ _ _ _ _ oA hc)
      · first
        | (have hc := b001_deposit_coord (pool.vaultB - pool.owedB)
              (amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA))
              (pool.lpSupply + MINIMUM_LIQUIDITY)
              (min (amountA * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
                (amountA * (pool.vaultB - pool.owedB) / (pool.vaultA - pool.owedA) *
                  (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)))
              eB (Nat.min_le_right _ _)
           exact b001_dep_conv _ _ _ _ _ _ oB hc)
        | (have hc := b001_deposit_coord (pool.vaultB - pool.owedB) amountB
              (pool.lpSupply + MINIMUM_LIQUIDITY)
              (min (amountB * (pool.vaultA - pool.owedA) / (pool.vaultB - pool.owedB) *
                  (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultA - pool.owedA))
                (amountB * (pool.lpSupply + MINIMUM_LIQUIDITY) / (pool.vaultB - pool.owedB)))
              eB (Nat.min_le_right _ _)
           exact b001_dep_conv _ _ _ _ _ _ oB hc)
  | withdraw w w' amount minimumAOut minimumBOut h =>
    unfold withdrawLiquidity at h
    ok_facts h
    all_goals
      try subst pool'
      dsimp only [Pool.effectiveA, Pool.effectiveB]
      apply b001_mul_sq_le
      · have houtA : amount * (pool.vaultA - pool.owedA) / (pool.lpSupply + MINIMUM_LIQUIDITY)
            ≤ pool.vaultA - pool.owedA :=
          Nat.le_of_lt (withdrawShare_lt amount (pool.vaultA - pool.owedA) pool.lpSupply eA
            (by omega))
        have hc := b001_withdraw_coord (pool.vaultA - pool.owedA) amount
          (pool.lpSupply + MINIMUM_LIQUIDITY)
          (amount * (pool.vaultA - pool.owedA) / (pool.lpSupply + MINIMUM_LIQUIDITY))
          (by omega) rfl houtA
        exact b001_wd_conv _ _ _ _ _ _ oA houtA (by omega) hc
      · have houtB : amount * (pool.vaultB - pool.owedB) / (pool.lpSupply + MINIMUM_LIQUIDITY)
            ≤ pool.vaultB - pool.owedB :=
          Nat.le_of_lt (withdrawShare_lt amount (pool.vaultB - pool.owedB) pool.lpSupply eB
            (by omega))
        have hc := b001_withdraw_coord (pool.vaultB - pool.owedB) amount
          (pool.lpSupply + MINIMUM_LIQUIDITY)
          (amount * (pool.vaultB - pool.owedB) / (pool.lpSupply + MINIMUM_LIQUIDITY))
          (by omega) rfl houtB
        exact b001_wd_conv _ _ _ _ _ _ oB houtB (by omega) hc
  | swap w w' inputIsA input minimumOutput h =>
    unfold swapTokens feeSplit swapOutput at h
    cases inputIsA <;> simp only [Bool.false_eq_true, false_and, true_and, not_false_eq_true,
        not_true_eq_false, ↓reduceIte] at h <;> ok_facts h <;>
      (try subst pool'
       dsimp only [Pool.effectiveA, Pool.effectiveB]
       apply Nat.mul_le_mul_right
       assumption)
  | claim w w' h =>
    unfold claimAdminFees at h
    simp only [debit, credit] at h
    repeat' (first | (split at h) | (split at *))
    all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
    all_goals
      obtain ⟨rfl, -⟩ := h
      dsimp only [Pool.effectiveA, Pool.effectiveB]
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul <;> omega
