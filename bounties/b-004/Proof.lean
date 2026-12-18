import LeanMultisig.Model.StateMachine

open LeanMultisig.Model

/-- One step of `spendingLimitUse`: `lastReset` never decreases, and if it
    stays the same then no period reset happened, so the amount used is
    deducted from `remainingAmount`. -/
theorem b004_spendingLimitUse_step (sl sl' : SpendingLimit) (useAmount now : Nat)
    (h : spendingLimitUse sl useAmount now = .ok sl') :
    sl.lastReset ≤ sl'.lastReset ∧
    (sl'.lastReset = sl.lastReset →
      useAmount ≤ sl.remainingAmount ∧
      sl'.remainingAmount = sl.remainingAmount - useAmount) := by
  unfold spendingLimitUse at h
  dsimp only at h
  split at h
  · rename_i hcond
    split at h
    · cases h
    · cases h
      have hc : sl.periodSeconds > 0 ∧ now > sl.lastReset ∧
          now - sl.lastReset > sl.periodSeconds := by
        simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hcond
      have hper : 0 < (now - sl.lastReset) / sl.periodSeconds :=
        Nat.div_pos (by omega) hc.1
      have hmul : 0 < ((now - sl.lastReset) / sl.periodSeconds) * sl.periodSeconds :=
        Nat.mul_pos hper hc.1
      constructor
      · show sl.lastReset ≤
          sl.lastReset + (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds
        omega
      · intro heq
        have heq2 : sl.lastReset +
            (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds =
            sl.lastReset := heq
        omega
  · split at h
    · cases h
    · rename_i hgt
      cases h
      refine ⟨Nat.le_refl _, fun _ => ⟨by omega, rfl⟩⟩

/-- `lastReset` is monotone along any successful sequence of uses. -/
theorem b004_spendingLimitUse_foldlM_lastReset_mono
    (uses : List (Nat × Nat)) (sl sl' : SpendingLimit)
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl') :
    sl.lastReset ≤ sl'.lastReset := by
  induction uses generalizing sl with
  | nil =>
    simp only [List.foldlM_nil] at h
    cases h
    exact Nat.le_refl _
  | cons u rest ih =>
    simp only [List.foldlM_cons] at h
    match hstep : spendingLimitUse sl u.1 u.2 with
    | .error e => rw [hstep] at h; cases h
    | .ok sl1 =>
      rw [hstep] at h
      have h1 := (b004_spendingLimitUse_step sl sl1 u.1 u.2 hstep).1
      have h2 := ih sl1 h
      omega

theorem LeanMultisig.Model.spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount := by
  induction uses generalizing sl with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact Nat.zero_le _
  | cons u rest ih =>
    simp only [List.foldlM_cons] at h
    match hstep : spendingLimitUse sl u.1 u.2 with
    | .error e => rw [hstep] at h; cases h
    | .ok sl1 =>
      rw [hstep] at h
      have hstep' := b004_spendingLimitUse_step sl sl1 u.1 u.2 hstep
      have hmono := b004_spendingLimitUse_foldlM_lastReset_mono rest sl1 sl' h
      have hsame1 : sl1.lastReset = sl.lastReset := by omega
      obtain ⟨hle, hrem⟩ := hstep'.2 hsame1
      have hrest := ih sl1 h (by omega)
      simp only [List.map_cons, List.sum_cons]
      omega
