import Postbasis.Policy

private theorem Postbasis.Policy.check_eq_zero_of_step_code_zero
    (s : State) (a : Action) (f : Facts)
    (hcode : (step s a f).code = 0) :
    check s a f = 0 := by
  by_cases hc : check s a f = 0
  · exact hc
  · exfalso
    unfold step at hcode
    simp [hc] at hcode

private theorem Postbasis.Policy.amount_le_of_step_code_zero_op_one
    (s : State) (a : Action) (f : Facts)
    (hcode : (step s a f).code = 0) (hop : a.op = 1) :
    a.amount ≤ s.balance := by
  have hcheck := check_eq_zero_of_step_code_zero s a f hcode
  have hauth : checkAuthorized s a f = 0 := by
    unfold check at hcheck
    rw [hop] at hcheck
    simp at hcheck
    all_goals try split at hcheck
    all_goals try split at hcheck
    all_goals try split at hcheck
    all_goals try split at hcheck
    all_goals first | exact hcheck | simp at hcheck
  unfold checkAuthorized at hauth
  rw [hop] at hauth
  simp at hauth
  all_goals try split at hauth
  all_goals try split at hauth
  all_goals try split at hauth
  all_goals try split at hauth
  all_goals try split at hauth
  all_goals try split at hauth
  all_goals try split at hauth
  all_goals try split at hauth
  all_goals try split at hauth
  all_goals try split at hauth
  all_goals simp_all

private theorem Postbasis.Policy.op_four_or_six_of_pending
    (t : State) (a : Action) (f : Facts)
    (hpend : t.pending = 1) (hcode : (step t a f).code = 0) :
    a.op = 4 ∨ a.op = 6 := by
  have hcheck := check_eq_zero_of_step_code_zero t a f hcode
  unfold check at hcheck
  repeat' split at hcheck
  · simp at hcheck
  · simp at hcheck
  · simp at hcheck
  · -- a.op == 6 branch
    right
    simp_all
  · -- checkAuthorized branch
    unfold checkAuthorized at hcheck
    rw [hpend] at hcheck
    simp at hcheck
    by_cases hop4 : a.op = 4
    · left
      exact hop4
    · exfalso
      simp [hop4] at hcheck
      all_goals try split at hcheck
      all_goals try split at hcheck
      all_goals try split at hcheck
      all_goals try split at hcheck
      all_goals try split at hcheck
      all_goals try split at hcheck
      all_goals try split at hcheck
      all_goals try split at hcheck
      all_goals simp_all

private theorem Postbasis.Policy.balance_step
    (s : State) (a : Action) (f : Facts) :
    (step s a f).state.balance.toNat +
        (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0)
      = s.balance.toNat := by
  by_cases hcode : (step s a f).code = 0
  · have hcheck : check s a f = 0 :=
      check_eq_zero_of_step_code_zero s a f hcode
    by_cases hop : a.op = 1
    · have hle : a.amount ≤ s.balance :=
        amount_le_of_step_code_zero_op_one s a f hcode hop
      have hleNat : a.amount.toNat ≤ s.balance.toNat :=
        UInt64.le_iff_toNat_le.mp hle
      unfold step commit
      simp [hcheck, hop, UInt64.toNat_sub_of_le s.balance a.amount hle] <;> omega
    · unfold step commit
      simp [hcheck, hop]
  · have hcheck : check s a f ≠ 0 := by
      intro hc
      apply hcode
      unfold step
      simp [hc, commit]
    unfold step
    simp [hcheck]

private theorem Postbasis.Policy.fold_balance
    (tr : List (Action × Facts)) (s : State) (n : Nat) :
    (tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, n)).1.balance.toNat +
    (tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, n)).2
      = s.balance.toNat + n := by
  induction tr generalizing s n with
  | nil => simp
  | cons af tr ih =>
    dsimp only [List.foldl_cons]
    have h := ih (s := (step s af.1 af.2).state)
      (n := n + (if (step s af.1 af.2).code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))
    have hb := balance_step s af.1 af.2
    dsimp only at h
    omega

theorem Postbasis.Policy.withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  constructor
  · have h := fold_balance tr s 0
    simpa using h
  · intro t a f hpend hcode
    exact op_four_or_six_of_pending t a f hpend hcode

